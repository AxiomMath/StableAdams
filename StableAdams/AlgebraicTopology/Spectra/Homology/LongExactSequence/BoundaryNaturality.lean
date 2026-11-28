module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
public import StableAdams.CategoryTheory.Monoidal.IntervalObject.CylinderMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the suspension identification and of the homology classes in `H`

* **`suspTensorIso_natural`**: the identification `suspension A ≅ A ⊗ F₀(S¹)` is natural (`cylinderMap`);
* `toH_natural`, **`hat_natural`**: for a map `f : E ⟶ E'` of spectra, the `H`-classes of `f_* x` are
  `[QK] ◁ [Qf]` of those of `x`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.IntervalObjectMappingCone StableAdams.PointedCircleIntervalQuotient
open scoped ZeroObject

/-- The suspension of a map. -/
abbrev suspMap {A A' : SymmetricSpectrum} (f : A ⟶ A') :
    suspension intervalSpectrum (intervalEnd 0) (intervalEnd 1) A ⟶
      suspension intervalSpectrum (intervalEnd 0) (intervalEnd 1) A' :=
  cylinderMap intervalSpectrum (intervalEnd 0) (intervalEnd 1) 0 0 0 0 f (𝟙 (0 : SymmetricSpectrum))
    (by simp) (by simp)

/-- **Naturality of the suspension identification.** -/
theorem suspTensorIso_natural {A A' : SymmetricSpectrum} (f : A ⟶ A') :
    suspMap f ≫ (suspTensorIso A').hom = (suspTensorIso A).hom ≫ f ▷ (freeSpectrum 0).obj PointedSSet.circle := by
  apply pushout.hom_ext
  · exact (isZero_zero SymmetricSpectrum).eq_of_src _ _
  · have h1 := suspTensorIso_path A
    have h2 := suspTensorIso_path A'
    change cylinderPath intervalSpectrum (intervalEnd 0) (intervalEnd 1) 0 0 ≫ _ = _
    rw [cylinderMap_path_assoc]
    change f ▷ intervalSpectrum ≫ suspensionPath intervalSpectrum (intervalEnd 0) (intervalEnd 1) A' ≫ _ = _
    rw [h2]
    rw [← Category.assoc]
    change _ = (suspensionPath intervalSpectrum (intervalEnd 0) (intervalEnd 1) A ≫ (suspTensorIso A).hom) ≫ _
    rw [h1, whisker_exchange]

set_option backward.isDefEq.respectTransparency true in
theorem whiskerRight_hom {X Y : CofSp} (u : X ⟶ Y) (Z : CofSp) : (u ▷ Z).hom = u.hom ▷ Z.obj := rfl

theorem cofIso_hom {X Y : CofSp} (e : X.obj ≅ Y.obj) : (cofIso e).hom = cofHom e.hom := rfl

set_option backward.isDefEq.respectTransparency true in
theorem whiskerLeft_hom (Z : CofSp) {X Y : CofSp} (u : X ⟶ Y) : (Z ◁ u).hom = Z.obj ◁ u.hom := rfl

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance] stableModelStructure

variable (K : SymmetricSpectrum) [MonObj K]

omit [MonObj K] in
set_option maxHeartbeats 1600000 in
theorem hh_whisker {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    (Kq K ◁ qmap f).hom = (cofRep.obj K ◁ cofRep.map f : cofRep.obj K ⊗ cofRep.obj E ⟶ cofRep.obj K ⊗ cofRep.obj E') := by
  rw [CofBdry.whiskerLeft_hom, cofHom_hom]

theorem sc_natural (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (w : ((trueGroups i).obj (CE K E).obj : Type)) :
    sc K i E' ((trueGroups i).map (Kq K ◁ qmap f).hom w) = hmapAdd K i f (sc K i E w) := by
  rw [hh_whisker, ← sc_apply, ← sc_apply]
  unfold hmapAdd
  exact tg_sq i (cofRep.obj K ◁ cofRep.map f) (cofRepπ.app K ▷ cofRep.obj E') (cofRepπ.app K ▷ cofRep.obj E)
    (K ◁ cofRep.map f) (whisker_exchange (cofRepπ.app K) (cofRep.map f)) w

theorem toH_natural (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (x : hom K i E) :
    toH K i (hmapAdd K i f x) = pmap i (cofibrantToMonoidalHo.map (Kq K ◁ qmap f)) (toH K i x) := by
  unfold toH
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq, Φ0_natural, AddEquiv.apply_symm_apply, sc_natural,
    AddEquiv.apply_symm_apply]

/-- **Naturality of `hat`.** -/
theorem hat_natural (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (x : hom K i E) :
    hat K i (hmapAdd K i f x) = pmap i (ob (Kq K) ◁ cofibrantToMonoidalHo.map (qmap f)) (hat K i x) := by
  have hμ := μI_natural (𝟙 (Kq K)) (qmap f)
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at hμ
  unfold hat
  have key : cofibrantToMonoidalHo.map (Kq K ◁ qmap f) ≫ (μI (Kq K) (Kq E')).inv =
      (μI (Kq K) (Kq E)).inv ≫ ob (Kq K) ◁ cofibrantToMonoidalHo.map (qmap f) := by
    rw [Iso.comp_inv_eq, Category.assoc, hμ, Iso.inv_hom_id_assoc]
  rw [toH_natural, ← pmap_comp, ← pmap_comp, key]

omit [MonObj K] in
theorem cofHom_comp {X Y Z : CofSp} (a : X.obj ⟶ Y.obj) (b : Y.obj ⟶ Z.obj) :
    cofHom (X := X) (Y := Y) a ≫ cofHom (X := Y) (Y := Z) b = cofHom (X := X) (Y := Z) (a ≫ b) := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  simp only [ObjectProperty.ι_map]
  rw [ObjectProperty.FullSubcategory.comp_hom, cofHom_hom, cofHom_hom, cofHom_hom]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
