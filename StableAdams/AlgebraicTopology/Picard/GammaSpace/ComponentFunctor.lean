module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.ComponentTransport
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SkeletonComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CoreProduct
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.CategoricalEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.GammaSpaceHomotopyTheory.PiZeroPow

namespace StableAdams.PicardGammaSpace.ComponentSegal

noncomputable section
universe u

def toPower (X : SSet.{u}) (n : ℕ) : (∏ᶜ fun _ : Fin n => X) ⟶ SSetPow X n where
  app U := ↾fun x i => (Pi.π (fun _ : Fin n => X) i).app U x
  naturality U V θ := by
    ext x
    funext i
    exact NatTrans.naturality_apply (Pi.π (fun _ : Fin n => X) i) θ x

theorem toPower_proj (X : SSet.{u}) (n : ℕ) (i : Fin n) :
    toPower X n ≫ powProj X n i = Pi.π (fun _ : Fin n => X) i := rfl

def powerIso (X : SSet.{u}) (n : ℕ) :
    (∏ᶜ fun _ : Fin n => X) ≅ SSetPow X n where
  hom := toPower X n
  inv := Pi.lift (powProj X n)
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, toPower_proj, Category.id_comp]
  inv_hom_id := by
    ext U x
    funext i
    change (Pi.lift (powProj X n) ≫ Pi.π (fun _ : Fin n => X) i).app U x = x i
    rw [Pi.lift_comp_π]
    rfl

def piComponentsEquiv (X : SSet.{u}) (n : ℕ) :
    (∏ᶜ fun _ : Fin n => X : SSet.{u}).π₀ ≃ (Fin n → X.π₀) :=
  (Equiv.ofBijective (mapπ₀ (powerIso X n).hom)
    (SSetW.isWeakEquivalence_of_isIso (powerIso X n).hom).bijective_mapπ₀).trans
      (piZeroPowEquiv X n)

theorem piComponentsEquiv_apply (X : SSet.{u}) (n : ℕ)
    (a : (∏ᶜ fun _ : Fin n => X : SSet.{u}).π₀) (i : Fin n) :
    piComponentsEquiv X n a i = mapπ₀ (Pi.π (fun _ : Fin n => X) i) a := by
  change mapπ₀ (powProj X n i) (mapπ₀ (toPower X n) a) = _
  rw [← mapπ₀_comp_apply, toPower_proj]

theorem catEquiv_weak {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : JInv.IsCatEquivJ f) : SSetW.IsWeakEquivalence f := by
  obtain ⟨g, ⟨h1⟩, ⟨h2⟩⟩ := CatLF.t2_of_isCatEquivJ f hf
  exact (simplicial_homotopy_equivalence_weak f g
    (CET.simpHom_of_J h1) (CET.simpHom_of_J h2)).1

theorem tuple_bijective {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {n : ℕ} (t : Fin n → (X ⟶ Y)) (ht : JInv.IsCatEquivJ (Pi.lift t)) :
    Function.Bijective (fun a : X.π₀ => fun i => mapπ₀ (t i) a) := by
  let := CoreProducts.pi_quasicategory (fun _ : Fin n => Y)
  have h := (piComponentsEquiv Y n).bijective.comp (catEquiv_weak (Pi.lift t) ht).bijective_mapπ₀
  have heq : (fun a : X.π₀ => piComponentsEquiv Y n (mapπ₀ (Pi.lift t) a)) =
      (fun a : X.π₀ => fun i => mapπ₀ (t i) a) := by
    funext a i
    rw [piComponentsEquiv_apply, ← mapπ₀_comp_apply, Pi.lift_comp_π]
  exact heq ▸ h

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hp : leftFibrations p)

def fibreIso (n : ℕ) : (CoCart.fib p (CoCart.vtx n) : SSet.{u}) ≅
    (CommaRect.Eb p (CoCart.pt n) : SSet.{u}) :=
  Subcomplex.eqToIso (KanFib.fib_eq p (CoCart.vtx n))

@[reassoc (attr := simp)]
theorem fibreIso_ι (n : ℕ) :
    (fibreIso p n).hom ≫ (CommaRect.Eb p (CoCart.pt n)).ι =
      (CoCart.fib p (CoCart.vtx n)).ι := rfl

def fibreComponentsEquiv (n : ℕ) :
    (CoCart.fib p (CoCart.vtx n) : SSet.{u}).π₀ ≃
      (CommaRect.Eb p (CoCart.pt n) : SSet.{u}).π₀ :=
  Equiv.ofBijective (mapπ₀ (fibreIso p n).hom)
    (SSetW.isWeakEquivalence_of_isIso (fibreIso p n).hom).bijective_mapπ₀

def functor : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ Type u :=
  StableAdams.SectionedFibrationClassification.finPtOfGamma ⋙ (AsSmall.up : StableAdams.SectionedFibrationClassification.FinPt ⥤ CoCart.FinS.{u}) ⋙
    ComponentTransport.functor (B := CoCart.FinS.{u}) p hp

theorem inert_transport {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n)
    (a : (CoCart.fib p (CoCart.vtx n) : SSet.{u}).π₀) :
    (functor p hp).map (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj n i) (fibreComponentsEquiv p n a) =
      fibreComponentsEquiv p 1 (mapπ₀ (T.t i) a) := by
  have H := ComponentTransport.map_mapπ₀_of_cylinder p hp
    (AsSmall.up.map (CoCart.ρ i))
    (fibreIso p n).hom (T.t i ≫ (fibreIso p 1).hom) (T.h i)
    (by rw [fibreIso_ι]; exact T.h_zero i)
    (by rw [Category.assoc, fibreIso_ι]; exact T.h_one i)
    (T.h_over i) a
  rw [mapπ₀_comp_apply] at H
  change ComponentTransport.map p hp (AsSmall.up.map (CoCart.ρ i))
    (mapπ₀ (fibreIso p n).hom a) = mapπ₀ (fibreIso p 1).hom (mapπ₀ (T.t i) a)
  exact H

theorem segal_bijective (hm : CoCart.IsSymMonPresentation p) (n : ℕ) :
    Function.Bijective (fun x : (functor p hp).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) =>
      fun i : Fin n => (functor p hp).map (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj n i) x) := by
  let : InnerFibration p := hm.1.1
  let : (CoCart.fib p (CoCart.vtx n) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact StableAdams.SectionedFibrationClassification.Span.fib_quasicategory p _
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p _
  obtain ⟨T, hT⟩ := hm.2 n
  have hb := tuple_bijective T.t hT
  let e := fibreComponentsEquiv p n
  let e1 := fibreComponentsEquiv p 1
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    congr 1
    apply hb.1
    funext i
    apply e1.injective
    exact (inert_transport p hp T i x).symm.trans
      ((congrFun hxy i).trans (inert_transport p hp T i y))
  · intro y
    obtain ⟨x, hx⟩ := hb.2 (fun i => e1.symm (y i))
    refine ⟨e x, ?_⟩
    funext i
    exact (inert_transport p hp T i x).trans
      ((congrArg e1 (congrFun hx i)).trans (e1.apply_symm_apply (y i)))

end
end StableAdams.PicardGammaSpace.ComponentSegal
