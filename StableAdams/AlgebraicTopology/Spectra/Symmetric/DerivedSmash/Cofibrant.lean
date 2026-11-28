module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.SmashCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.LevelPushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cofibrant symmetric spectra

* `IsCof`, `CofSp`: projectively cofibrant symmetric spectra (`⊥ ⟶ X` a `genI`-cofibration) and
  their full subcategory;
* `isCof_tensor`, `isCof_unit`: cofibrant spectra are closed under the actual relative smash
  (Matrix pushout-product axiom `pp_llp_genI`) and contain the sphere `𝕊 = 𝟙_`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty

set_option linter.style.haveILetI false

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab

/-- Projectively cofibrant symmetric spectra. -/
def IsCof : ObjectProperty SymmetricSpectrum := fun X => genI.rlp.llp (initial.to X)

/-- The full subcategory of cofibrant symmetric spectra. -/
abbrev CofSp := IsCof.FullSubcategory

/-- **Cofibrant spectra are closed under the relative smash.** -/
theorem isCof_tensor {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) : IsCof (A ⊗ B) := by
  have h := pp_llp_genI (initial.to A) (initial.to B) hA hB
  have h' : genI.rlp.llp (A ◁ initial.to B) :=
    (MorphismProperty.arrow_mk_iso_iff (genI.rlp.llp)
      (ppInitIso' (CategoryTheory.Arrow.mk (initial.to B)) initialIsInitial (W := A))).1 h
  have hI : IsInitial (A ⊗ ⊥_ SymmetricSpectrum) := tensorInitial A initialIsInitial
  have e : initial.to (A ⊗ B) = initial.to (A ⊗ ⊥_ SymmetricSpectrum) ≫ (A ◁ initial.to B) :=
    initial.hom_ext _ _
  change genI.rlp.llp (initial.to (A ⊗ B))
  rw [e]
  haveI : IsIso (initial.to (A ⊗ ⊥_ SymmetricSpectrum)) :=
    isIso_of_isInitial initialIsInitial hI _
  exact genI.rlp.llp.comp_mem _ _ (MorphismProperty.llp_of_isIso _ _) h'

/-- **The sphere is cofibrant.** -/
theorem isCof_unit : IsCof (𝟙_ SymmetricSpectrum) := by
  letI := projLevelModel
  have h := unit_isCofibrant
  rw [HomotopicalAlgebra.isCofibrant_iff, HomotopicalAlgebra.cofibration_iff] at h
  exact h

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
