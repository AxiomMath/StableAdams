module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensoring the actual mapping cone on the left

Inputs: the internal cocones (`StableAdams.IntervalObjectMappingCone`: `cone`, `attachedCone`, `attachedCollapse`).
For a symmetric spectrum `M` and `h : A ⟶ B`:

* `tensorPoint_left`: `M ◁ (A ⟶ A ⊗ I) ≫ α⁻¹ = (M ⊗ A ⟶ (M ⊗ A) ⊗ I)`;
* **`coneIso M A : cone (M ⊗ A) ≅ M ⊗ cone A`**, carrying `conePath` to `α ≫ M ◁ conePath`, `coneBase` to `M ◁ coneBase`;
* **`attIso M h : C(M ◁ h) ≅ M ⊗ C(h)`**, carrying `attachedBase (M ◁ h)` to `M ◁ attachedBase h`;
* **`attIso_collapse`**: the Puppe collapse of `M ◁ h`, followed by `suspension ≅ − ⊗ F₀S¹`, is the collapse of `h`
  whiskered by `M`, followed by `α⁻¹`.
-/

open CategoryTheory Limits MonoidalCategory

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.TensorCone

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open scoped ZeroObject

variable (M : SymmetricSpectrum)

theorem tensorPoint_left (k : 𝟙_ SymmetricSpectrum ⟶ intervalSpectrum) (A : SymmetricSpectrum) :
    M ◁ tensorPoint k A ≫ (α_ M A intervalSpectrum).inv = tensorPoint k (M ⊗ A) := by
  simp [tensorPoint]

theorem tensor_zero_isZero : IsZero (M ⊗ (0 : SymmetricSpectrum)) :=
  IsInitial.isZero (IsInitial.isInitialObj (tensorLeft M) _ (isZero_zero SymmetricSpectrum).isInitial)

/-- The left tensor of the cone square. -/
theorem cone_tensor_pushout (A : SymmetricSpectrum) :
    IsPushout (tensorPoint (intervalEnd 1) (M ⊗ A)) (0 : M ⊗ A ⟶ (0 : SymmetricSpectrum))
      ((α_ M A intervalSpectrum).hom ≫ M ◁ conePath intervalSpectrum (intervalEnd 1) A)
      (0 : (0 : SymmetricSpectrum) ⟶ M ⊗ cone intervalSpectrum (intervalEnd 1) A) := by
  have h := (IsPushout.of_hasPushout (tensorPoint (intervalEnd 1) A) (0 : A ⟶ (0 : SymmetricSpectrum))).map
    (tensorLeft M)
  refine h.of_iso (Iso.refl _) (α_ M A intervalSpectrum).symm (tensor_zero_isZero M).isoZero (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa using tensorPoint_left M (intervalEnd 1) A
  · exact (isZero_zero _).eq_of_tgt _ _
  · simp [conePath]
  · exact (tensor_zero_isZero M).eq_of_src _ _

/-- **`cone (M ⊗ A) ≅ M ⊗ cone A`.** -/
def coneIso (A : SymmetricSpectrum) :
    cone intervalSpectrum (intervalEnd 1) (M ⊗ A) ≅ M ⊗ cone intervalSpectrum (intervalEnd 1) A :=
  (IsPushout.of_hasPushout (tensorPoint (intervalEnd 1) (M ⊗ A)) (0 : M ⊗ A ⟶ (0 : SymmetricSpectrum))).isoIsPushout
    _ _ (cone_tensor_pushout M A)

@[reassoc] theorem coneIso_path (A : SymmetricSpectrum) :
    conePath intervalSpectrum (intervalEnd 1) (M ⊗ A) ≫ (coneIso M A).hom =
      (α_ M A intervalSpectrum).hom ≫ M ◁ conePath intervalSpectrum (intervalEnd 1) A :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

@[reassoc] theorem coneIso_base (A : SymmetricSpectrum) :
    coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ⊗ A) ≫ (coneIso M A).hom =
      M ◁ coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A := by
  rw [coneBase, Category.assoc, coneIso_path, ← tensorPoint_left M (intervalEnd 0) A, Category.assoc,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
  rfl

theorem whisker_zero {X Y : SymmetricSpectrum} : M ◁ (0 : X ⟶ Y) = 0 := by
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ (0 : SymmetricSpectrum)) ≫ (0 : (0 : SymmetricSpectrum) ⟶ Y) by simp,
    MonoidalCategory.whiskerLeft_comp, (tensor_zero_isZero M).eq_of_src (M ◁ (0 : (0 : SymmetricSpectrum) ⟶ Y)) 0,
    comp_zero]

/-- The left tensor of the mapping-cone square. -/
theorem att_tensor_pushout {A B : SymmetricSpectrum} (h : A ⟶ B) :
    IsPushout (M ◁ h) (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ⊗ A))
      (M ◁ attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)
      ((coneIso M A).hom ≫ M ◁ (pushout.inr h (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A))) := by
  have hp := (IsPushout.of_hasPushout h (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A)).map
    (tensorLeft M)
  refine hp.of_iso (Iso.refl _) (Iso.refl _) (coneIso M A).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · change M ◁ coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A ≫ (coneIso M A).inv =
      𝟙 _ ≫ coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ⊗ A)
    rw [Category.id_comp, Iso.comp_inv_eq, coneIso_base]
  · simp [attachedBase]
  · simp

/-- **`C(M ◁ h) ≅ M ⊗ C(h)`.** -/
def attIso {A B : SymmetricSpectrum} (h : A ⟶ B) :
    attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ◁ h) ≅
      M ⊗ attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) h :=
  (IsPushout.of_hasPushout (M ◁ h) (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ⊗ A))).isoIsPushout
    _ _ (att_tensor_pushout M h)

@[reassoc] theorem attIso_base {A B : SymmetricSpectrum} (h : A ⟶ B) :
    attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ◁ h) ≫ (attIso M h).hom =
      M ◁ attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

@[reassoc] theorem attIso_inr {A B : SymmetricSpectrum} (h : A ⟶ B) :
    pushout.inr (M ◁ h) (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ⊗ A)) ≫ (attIso M h).hom =
      (coneIso M A).hom ≫ M ◁ (pushout.inr h (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A)) :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

/-- **The collapse of `M ◁ h` is the collapse of `h` whiskered by `M`** (through `suspension ≅ − ⊗ F₀S¹`). -/
theorem attIso_collapse {A B : SymmetricSpectrum} (h : A ⟶ B) :
    attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ◁ h) ≫ (suspTensorIso (M ⊗ A)).hom =
      (attIso M h).hom ≫ M ◁ attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h ≫
        M ◁ (suspTensorIso A).hom ≫ (α_ M A ((freeSpectrum 0).obj PointedSSet.circle)).inv := by
  have e1 : pushout.inl (tensorPoint (intervalEnd 1) (M ⊗ A)) (0 : M ⊗ A ⟶ (0 : SymmetricSpectrum)) ≫
      pushout.inr (M ◁ h) (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ⊗ A)) =
      attachedPath intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ◁ h) := rfl
  have e2 : conePath intervalSpectrum (intervalEnd 1) A ≫
      pushout.inr h (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) A) =
      attachedPath intervalSpectrum (intervalEnd 0) (intervalEnd 1) h := rfl
  have e3 : pushout.inl (tensorPoint (intervalEnd 1) (M ⊗ A)) (0 : M ⊗ A ⟶ (0 : SymmetricSpectrum)) ≫
      (coneIso M A).hom = (α_ M A intervalSpectrum).hom ≫ M ◁ conePath intervalSpectrum (intervalEnd 1) A :=
    coneIso_path M A
  have e4 : attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ◁ h) =
      pushout.inl (M ◁ h) (coneBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ⊗ A)) := rfl
  apply pushout.hom_ext
  · rw [← e4, attachedCollapse_base_assoc, attIso_base_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      attachedCollapse_base, whisker_zero, zero_comp, zero_comp]
  · apply pushout.hom_ext
    · rw [reassoc_of% e1, attachedCollapse_path_assoc, suspTensorIso_path, attIso_inr_assoc, reassoc_of% e3]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
      rw [reassoc_of% e2, attachedCollapse_path_assoc, suspTensorIso_path, associator_inv_naturality_right,
        Iso.hom_inv_id_assoc]
    · exact (isZero_zero _).eq_of_src _ _

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.TensorCone
