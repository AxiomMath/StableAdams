module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.LevelKan
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.SequentialLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitFunctoriality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R^∞` on `J`-fibrant spectra

* **`rMap_levelW_of_rlp_J`**: for every `J`-fibrant (= level-Kan `Ω`) spectrum `Z`, `r_Z : Z ⟶ R Z` is
  level weak (no injective fibrancy: compare with an injective replacement through the naturality of
  `r`, `rMap_levelW` and `R_levelW`); hence every transition `R^i(r_Z)` and
  **`rInfι_levelW_of_rlp_J`**: `Z ⟶ R^∞ Z` is level weak.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.Inj

noncomputable section

/-- **`r_Z` is level weak for every `J`-fibrant `Z`.** -/
theorem rMap_levelW_of_rlp_J {Z : SymmetricSpectrum} (hZ : J.rlp (terminal.from Z)) :
    levelW (rMap Z) := by
  obtain ⟨hK, hΩ⟩ := (rlp_genJ_terminal_iff_omega Z).1 hZ
  obtain ⟨Z', e, -, hw, hf⟩ := injLevel_replacement Z
  have hZ' : IsInjectiveFibrant Z' := hf
  have hΩ' : IsOmegaSpectrum Z' := (isOmegaSpectrum_iff_of_levelW e hw hK hZ'.isLevelKan).1 hΩ
  have h1 : levelW (e ≫ rMap Z') := levelW_comp hw (rMap_levelW Z' hZ' hZ'.isLevelKan hΩ')
  rw [← rMap_natural] at h1
  exact levelW_of_comp_left (R_levelW e hK hZ'.isLevelKan hw) h1

/-- **`Z ⟶ R^∞ Z` is level weak for every `J`-fibrant `Z`.** -/
theorem rInfι_levelW_of_rlp_J {Z : SymmetricSpectrum} (hZ : J.rlp (terminal.from Z)) :
    levelW (rInfι Z) := by
  obtain ⟨hK, -⟩ := (rlp_genJ_terminal_iff_omega Z).1 hZ
  exact levelW_colimit_ι_zero (rTower Z) fun n => by
    rw [rTower_map_succ]
    exact Rpow_levelW n (rMap Z) hK (R_isLevelKan hK) (rMap_levelW_of_rlp_J hZ)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
