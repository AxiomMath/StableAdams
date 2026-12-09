module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.SegalTransport
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CoreProduct
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.LeftFibration
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.CategoricalEquivalence
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibration
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification PrefixSlice
open StableAdams.PicardGammaSpace

namespace StableAdams.PicardGammaSpace.RelativeCoreMonoidal

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) [InnerFibration p]

attribute [local instance] RelativeCoreSegal.fiber_quasi CoreProducts.pi_quasicategory
attribute [local instance] CoreProducts.pi_kan

abbrev projection := (RelativeCore.relativeCore p).ι ≫ p

private def coreIso {V W : SSet.{u}} [V.Quasicategory] [W.Quasicategory]
    (e : V ≅ W) : (Core.core V : SSet.{u}) ≅ (Core.core W : SSet.{u}) where
  hom := Core.coreMap e.hom
  inv := Core.coreMap e.inv
  hom_inv_id := by rw [← CET.coreMap_comp, e.hom_inv_id, CET.coreMap_id]
  inv_hom_id := by rw [← CET.coreMap_comp, e.inv_hom_id, CET.coreMap_id]

def fiberIso (n : ℕ) :
    (CoCart.fib (projection p) (CoCart.vtx n) : SSet.{u}) ≅
      RelativeCoreSegal.fiberCore p n := by
  let := Span.fib_quasicategory p (CoCart.vtx n)
  exact Subcomplex.eqToIso (KanFib.fib_eq (projection p) (CoCart.vtx n)) ≪≫
    RelativeCore.fiberCoreIso p (CoCart.vtx n) ≪≫
    coreIso (Subcomplex.eqToIso (KanFib.fib_eq p (CoCart.vtx n)).symm)

theorem fiberIso_ι (n : ℕ) :
    (fiberIso p n).hom ≫
      (Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})).ι ≫
      (CoCart.fib p (CoCart.vtx n)).ι =
    (CoCart.fib (projection p) (CoCart.vtx n)).ι ≫ (RelativeCore.relativeCore p).ι := by
  ext U s
  rfl

theorem fiberIso_inv_ι (n : ℕ) :
    (fiberIso p n).inv ≫ (CoCart.fib (projection p) (CoCart.vtx n)).ι ≫
      (RelativeCore.relativeCore p).ι =
    (Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})).ι ≫
      (CoCart.fib p (CoCart.vtx n)).ι := by
  rw [← fiberIso_ι, Iso.inv_hom_id_assoc]

private theorem vI_natural {K L : SSet.{u}} (f : K ⟶ L) (t : Fin 2) :
    CoCart.vI K t ≫ (f ▷ Δ[1]) = f ≫ CoCart.vI L t := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, CoCart.vI, lift_fst_assoc,
      lift_fst, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, whiskerRight_snd, CoCart.vI, lift_snd,
      SSet.comp_const]

def segalTransport {n : ℕ} (T : CoCart.SegalTransport p n)
    (hp : CoCart.IsCoCartesianFibration p) :
    CoCart.SegalTransport (projection p) n where
  h i := ((fiberIso p n).hom ▷ Δ[1]) ≫ RelativeCoreSegal.transport p T i
  t i := (fiberIso p n).hom ≫ Core.coreMap (T.t i) ≫ (fiberIso p 1).inv
  h_zero i := by
    rw [← cancel_mono (RelativeCore.relativeCore p).ι]
    rw [← Category.assoc, vI_natural, Category.assoc, Category.assoc,
      RelativeCoreSegal.transport_zero, fiberIso_ι]
  h_one i := by
    rw [← cancel_mono (RelativeCore.relativeCore p).ι]
    rw [← Category.assoc, vI_natural, Category.assoc, Category.assoc,
      RelativeCoreSegal.transport_one]
    simp only [Category.assoc, fiberIso_inv_ι]
  h_over i := by
    change (((fiberIso p n).hom ▷ Δ[1]) ≫ RelativeCoreSegal.transport p T i) ≫
      (RelativeCore.relativeCore p).ι ≫ p = _
    rw [Category.assoc, RelativeCoreSegal.transport_over, ← Category.assoc,
      whiskerRight_snd]
  h_coCart i x :=
    CoCart.leftFibration_isCoCartesian (projection p)
      (RelativeCore.relativeCore_leftFibration p hp) _

theorem coreMap_catEquiv {V W : SSet.{u}} [V.Quasicategory] [W.Quasicategory]
    (f : V ⟶ W) (hf : JInv.IsCatEquivJ f) :
    JInv.IsCatEquivJ (Core.coreMap f) := by
  obtain ⟨g, ⟨h1⟩, ⟨h2⟩⟩ := CatLF.t2_of_isCatEquivJ f hf
  have H1 := CET.coreJHom h1
  have H2 := CET.coreJHom h2
  rw [CET.coreMap_comp, CET.coreMap_id] at H1 H2
  exact JInv.isCatEquivJ_of_jInverse (Core.coreMap f) (Core.coreMap g) H2 H1

theorem core_segal_catEquiv {I : Type} (F : I → SSet.{u})
    [∀ i, (F i).Quasicategory] {V : SSet.{u}} [V.Quasicategory]
    (f : ∀ i, V ⟶ F i) (hf : JInv.IsCatEquivJ (Pi.lift f)) :
    JInv.IsCatEquivJ (Pi.lift fun i => Core.coreMap (f i)) := by
  have H := JHomotopyEquivalence.isCatEquivJ_comp (coreMap_catEquiv (Pi.lift f) hf)
    (JHomotopyEquivalence.isCatEquivJ_of_iso (CoreProducts.coreProductIso F))
  have heq : Core.coreMap (Pi.lift f) ≫ (CoreProducts.coreProductIso F).hom =
      Pi.lift fun i => Core.coreMap (f i) := by
    apply Pi.hom_ext
    intro i
    change (Core.coreMap (Pi.lift f) ≫ CoreProducts.toProduct F) ≫ Pi.π _ i = _
    rw [Category.assoc, CoreProducts.toProduct_π, ← CET.coreMap_comp,
      Pi.lift_comp_π, Pi.lift_comp_π]
  rwa [heq] at H

theorem segalTransport_catEquiv {n : ℕ} (T : CoCart.SegalTransport p n)
    (hp : CoCart.IsCoCartesianFibration p) (hT : JInv.IsCatEquivJ (Pi.lift T.t)) :
    JInv.IsCatEquivJ (Pi.lift (segalTransport p T hp).t) := by
  let prodIso := Limits.Pi.mapIso fun _ : Fin n => (fiberIso p 1).symm
  have H := JHomotopyEquivalence.isCatEquivJ_comp
    (JHomotopyEquivalence.isCatEquivJ_comp (JHomotopyEquivalence.isCatEquivJ_of_iso (fiberIso p n))
      (core_segal_catEquiv
        (fun _ : Fin n => (CoCart.fib p (CoCart.vtx 1) : SSet.{u})) T.t hT))
    (JHomotopyEquivalence.isCatEquivJ_of_iso prodIso)
  have heq :
      ((fiberIso p n).hom ≫ (Pi.lift fun i => Core.coreMap (T.t i))) ≫ prodIso.hom =
        Pi.lift (segalTransport p T hp).t := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Pi.lift_comp_π, prodIso, Pi.mapIso_hom_π]
    simp only [Category.assoc, Pi.lift_comp_π_assoc]
    rfl
  rwa [heq] at H

theorem relativeCore_isSymMonPresentation (hp : CoCart.IsSymMonPresentation p) :
    CoCart.IsSymMonPresentation (projection p) := by
  refine ⟨(CoCart.leftFibration_isCoCartesianFibration _
    (RelativeCore.relativeCore_leftFibration p hp.1)).1, ?_⟩
  intro n
  obtain ⟨T, hT⟩ := hp.2 n
  exact ⟨segalTransport p T hp.1, segalTransport_catEquiv p T hp.1 hT⟩

omit [InnerFibration p] in
theorem relativeCore_monoidal (hp : CoCart.IsSymMonPresentation p) :
    CoCart.IsSymMonPresentation ((RelativeCore.relativeCore p).ι ≫ p) := by
  let := hp.1.1
  exact relativeCore_isSymMonPresentation p hp

end
end StableAdams.PicardGammaSpace.RelativeCoreMonoidal
