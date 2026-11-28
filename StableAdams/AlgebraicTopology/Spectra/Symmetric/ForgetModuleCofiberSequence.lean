module

public import StableAdams.CategoryTheory.Monoidal.IntervalObject.Suspension
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapse of the cone of a zero map is an isomorphism

Let `C` be a braided closed monoidal category with a zero object and finite limits and colimits,
and let `I` be an object with two points `k₀ k₁ : 𝟙_ C ⟶ I`. For every `A`, the collapse
`attachedCollapse I k₀ k₁ (0 : A ⟶ 0)` of the cone of `A ⟶ 0` onto the suspension of `A` is an
isomorphism (`isIso_attachedCollapse_zero`), with inverse `collapseZeroInv`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

attribute [-instance] CategoryTheory.catToReflQuiver

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace StableAdams.PLocalPicardGroup.CoefficientModuleCofiber

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
 StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.IntervalObjectMappingCone
  StableAdams.SectionedFibrationClassification.SymSp.ModLim

/-! ### The collapse of the cone of a zero map is an isomorphism -/

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasFiniteColimits C] [HasFiniteLimits C] [HasZeroObject C]
  [HasZeroMorphisms C]
variable (I : C) (k₀ k₁ : 𝟙_ C ⟶ I)

/-- The inverse of the collapse `C(A ⟶ 0) ⟶ ΣA`. -/
def collapseZeroInv (A : C) : suspension I k₀ k₁ A ⟶ attachedCone I k₀ k₁ (0 : A ⟶ (0 : C)) :=
  pushout.desc (0 : (0 : C) ⟶ _) (attachedPath I k₀ k₁ (0 : A ⟶ (0 : C))) (by
    apply coprod.hom_ext
    · simp only [coprod.inl_desc_assoc, endpointPair, zero_comp]
      rw [attachedPath, ← Category.assoc, ← coneBase, ← pushout.condition, zero_comp]
    · simp only [coprod.inr_desc_assoc, endpointPair, zero_comp]
      rw [attachedPath, ← Category.assoc, cone_one, zero_comp])

/-- **The collapse of the cone of `A ⟶ 0` onto the suspension `ΣA` is an isomorphism.** -/
theorem isIso_attachedCollapse_zero (A : C) :
    IsIso (attachedCollapse I k₀ k₁ (0 : A ⟶ (0 : C))) := by
  refine ⟨⟨collapseZeroInv I k₀ k₁ A, ?_, ?_⟩⟩
  · apply pushout.hom_ext
    · exact (isZero_zero C).eq_of_src _ _
    · apply pushout.hom_ext
      · change conePath I k₁ A ≫ pushout.inr _ _ ≫ attachedCollapse I k₀ k₁ (0 : A ⟶ (0 : C)) ≫
          collapseZeroInv I k₀ k₁ A = conePath I k₁ A ≫ pushout.inr _ _ ≫ 𝟙 _
        rw [← Category.assoc (conePath I k₁ A), ← attachedPath, attachedCollapse_path_assoc,
          Category.comp_id]
        exact pushout.inr_desc _ _ _
      · exact (isZero_zero C).eq_of_src _ _
  · apply pushout.hom_ext
    · exact (isZero_zero C).eq_of_src _ _
    · change suspensionPath I k₀ k₁ A ≫ collapseZeroInv I k₀ k₁ A ≫ attachedCollapse I k₀ k₁ _ =
        suspensionPath I k₀ k₁ A ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc]
      change (pushout.inr _ _ ≫ pushout.desc _ _ _) ≫ _ = _
      rw [pushout.inr_desc, attachedCollapse_path]

end Generic

variable (K : SymmetricSpectrum) [MonObj K]

attribute [local instance] stableModelStructure modModel

end StableAdams.PLocalPicardGroup.CoefficientModuleCofiber
