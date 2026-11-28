module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import Mathlib.CategoryTheory.Limits.Preserves.Over
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.LiftingProperty
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of level fibrations

* `rlp_J_colimMap_sset` (filtered `K`): filtered colimits of Kan fibrations are Kan fibrations;
* `levelF_colimMap_filtered`: the same for level fibrations of symmetric spectra.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

section Generic

variable {K : Type} [SmallCategory K] [IsFiltered K]

/-- Filtered colimits of Kan fibrations are Kan fibrations. -/
theorem rlp_J_colimMap_sset {A B : K ⥤ SSet.{0}} (p : A ⟶ B)
    (hp : ∀ j, SSet.modelCategoryQuillen.J.rlp (p.app j)) :
    SSet.modelCategoryQuillen.J.rlp (colimMap p) := by
  intro X Y i hi
  have hi' := hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨a⟩⟩ := hi
  exact KQFiltered.hasLiftingProperty_colimMap _ p (fun j => hp j _ hi')

/-- **Filtered colimits of level fibrations are level fibrations.** -/
theorem levelF_colimMap_filtered {F G : K ⥤ SymmetricSpectrum} (f : F ⟶ G)
    (hf : ∀ j, levelF (f.app j)) : levelF (colimMap f) := fun n => by
  change SSet.modelCategoryQuillen.J.rlp ((levF n).map (colimMap f))
  rw [map_colimMap_eq]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
    (MorphismProperty.comp_mem _ _ _ (rlp_J_colimMap_sset _ (fun j => hf j n))
      (MorphismProperty.rlp_of_isIso _ _))

end Generic

end

end StableAdams.ConnectiveComplexKTheory.SymStab
