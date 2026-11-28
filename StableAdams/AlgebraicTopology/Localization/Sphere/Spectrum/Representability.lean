/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local objects of the `p`-local model are level-Kan `Ω`-spectra

A `J_p`-fibrant symmetric spectrum is a level-Kan `Ω`-spectrum (`local_kan_omega`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.LevelToStableHomotopyGroup

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Local objects of the `p`-local model are level-Kan `Ω`-spectra. -/
theorem local_kan_omega (p : ℕ) {E : SymmetricSpectrum} (hE : (Jp p).rlp (terminal.from E)) :
    IsLevelKan E ∧ IsOmegaSpectrum E :=
  ((rlp_genJp_terminal_iff_smul p E).1 hE).1

end StableAdams.PLocalPicardGroup.LocalSphere
