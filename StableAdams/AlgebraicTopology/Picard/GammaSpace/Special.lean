module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.CommaCylinder
public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.ComponentFunctor
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.FiberDiagram
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CoreProduct
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.PicardSpecial

noncomputable section
universe u

def tuple {K X : SSet.{u}} {n : ℕ} (t : Fin n → (K ⟶ X)) : K ⟶ SSetPow X n where
  app U := ↾fun x i => (t i).app U x
  naturality U V θ := by
    ext x
    funext i
    exact NatTrans.naturality_apply (t i) θ x

theorem tuple_comp {K L X : SSet.{u}} {n : ℕ} (f : K ⟶ L) (t : Fin n → (L ⟶ X)) :
    f ≫ tuple t = tuple (fun i => f ≫ t i) := rfl

theorem tuple_powMap {K X Y : SSet.{u}} {n : ℕ} (t : Fin n → (K ⟶ X)) (f : X ⟶ Y) :
    tuple t ≫ powMap f n = tuple (fun i => t i ≫ f) := rfl

theorem tuple_eq_pi {K X : SSet.{u}} {n : ℕ} (t : Fin n → (K ⟶ X)) :
    tuple t = Pi.lift t ≫ (ComponentSegal.powerIso X n).hom := by
  ext U x
  funext i
  change (t i).app U x = (Pi.lift t ≫ Pi.π (fun _ : Fin n => X) i).app U x
  rw [Pi.lift_comp_π]

def segal (X : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}) (n : ℕ) :
    X.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ⟶ SSetPow (X.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) n :=
  tuple (fun i => X.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj n i))

theorem segal_natural {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}} (η : X ⟶ Y) (n : ℕ) :
    segal X n ≫ powMap (η.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) n =
      η.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) ≫ segal Y n := by
  ext U x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (η.naturality (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj n i)) U) x

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})

def fibreIncl (n : ℕ) :
    (CoCart.fib p (CoCart.vtx n) : SSet.{u}) ⟶ (PicardGamma.diagram p).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) :=
  (ComponentSegal.fibreIso p n).hom ≫ CommaRect.incl p (CoCart.pt n)

theorem fibreIncl_weak (hp : leftFibrations p) (n : ℕ) :
    SSetW.IsWeakEquivalence (fibreIncl p n) :=
  (SSetW.isWeakEquivalence_of_isIso (ComponentSegal.fibreIso p n).hom).comp
    (CommaRect.incl_weak p (CoCart.pt n) hp)

def segalCylinder {n : ℕ} (T : CoCart.SegalTransport p n) :
    (CoCart.fib p (CoCart.vtx n) : SSet.{u}) ⊗ Δ[1] ⟶
      SSetPow ((PicardGamma.diagram p).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) n :=
  tuple (fun i => CommaCylinder.cylinder p (AsSmall.up.map (CoCart.ρ i))
    (T.h i) (T.h_over i))

theorem segalCylinder_zero {n : ℕ} (T : CoCart.SegalTransport p n) :
    SSet.ι₀ ≫ segalCylinder p T = fibreIncl p n ≫ segal (PicardGamma.diagram p) n := by
  rw [← CommaCylinder.vI_zero]
  have hh (i : Fin n) := CommaCylinder.cylinder_zero p (AsSmall.up.map (CoCart.ρ i))
    (ComponentSegal.fibreIso p n).hom (T.h i) (T.h_over i)
    (by rw [ComponentSegal.fibreIso_ι]; exact T.h_zero i)
  ext U x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hh i) U) x

theorem segalCylinder_one {n : ℕ} (T : CoCart.SegalTransport p n) :
    SSet.ι₁ ≫ segalCylinder p T = tuple T.t ≫ powMap (fibreIncl p 1) n := by
  rw [← CommaCylinder.vI_one]
  have hh (i : Fin n) := CommaCylinder.cylinder_one p (AsSmall.up.map (CoCart.ρ i))
    (T.t i ≫ (ComponentSegal.fibreIso p 1).hom) (T.h i) (T.h_over i)
    (by rw [Category.assoc, ComponentSegal.fibreIso_ι]; exact T.h_one i)
  ext U x
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hh i) U) x

theorem diagram_special (hp : leftFibrations p) (hm : CoCart.IsSymMonPresentation p) (n : ℕ) :
    SSetW.IsWeakEquivalence (segal (PicardGamma.diagram p) n) := by
  let := hm.1.1
  let : (CoCart.fib p (CoCart.vtx n) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx n)
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  let := CoreProducts.pi_quasicategory (fun _ : Fin n =>
    (CoCart.fib p (CoCart.vtx 1) : SSet.{u}))
  obtain ⟨T, hT⟩ := hm.2 n
  have ht : SSetW.IsWeakEquivalence (tuple T.t) := by
    rw [tuple_eq_pi]
    exact (ComponentSegal.catEquiv_weak (Pi.lift T.t) hT).comp
      (SSetW.isWeakEquivalence_of_isIso _)
  have hw := ht.comp (isWeakEquivalence_powMap (fibreIncl_weak p hp 1) n)
  have hc : SSetW.IsWeakEquivalence
      (fibreIncl p n ≫ segal (PicardGamma.diagram p) n) :=
    IsWeakHomotopyEquivalence.of_homotopic
      (KanQuillen.homotopic_of_homotopy (segalCylinder p T)
        (segalCylinder_zero p T) (segalCylinder_one p T)).symm hw
  exact SSetW.IsWeakEquivalence.of_comp_right (fibreIncl_weak p hp n) hc

theorem gamma_special (hp : leftFibrations p) (hm : CoCart.IsSymMonPresentation p) :
    (PicardGamma.gamma p).IsSpecial := by
  intro n
  have hw := (diagram_special p hp hm n).comp
    (isWeakEquivalence_powMap (PicardGamma.quotient_weak p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) n)
  rw [segal_natural] at hw
  exact SSetW.IsWeakEquivalence.of_comp_right
    (PicardGamma.quotient_weak p hp hm (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) hw

end
end StableAdams.PicardGammaSpace.PicardSpecial
