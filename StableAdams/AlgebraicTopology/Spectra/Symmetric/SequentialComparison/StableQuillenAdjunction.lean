module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.BousfieldFriedlanderFibration
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.StableFibrationCofibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `V ⊣ U` on `J`-fibrant symmetric spectra

* **`WOmega_iff_U_stable_of_fibrant`**: between `J`-fibrant symmetric spectra, `f ∈ W_Ω` iff `U f` is a
  Bousfield–Friedlander stable weak equivalence (`W_Ω = levelW` there, and level detection
  for retained `Ω`-spectra).
* `U_fibrant`: `U` carries `J`-fibrant symmetric spectra to level-Kan `Ω`-spectra which are BF fibrant.

No assertion that `U` preserves stable weak maps of arbitrary symmetric spectra is made.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- **`U` preserves and detects stable weak maps between fibrant objects.** -/
theorem WOmega_iff_U_stable_of_fibrant {E B : SymmetricSpectrum} (f : E ⟶ B)
    (hE : J.rlp (terminal.from E)) (hB : J.rlp (terminal.from B)) :
    WOmega f ↔ StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (forgetSeq.map f) := by
  rw [WOmega_iff_levelW_of_rlp_terminal f hE hB, levelW_iff_forgetSeq]
  exact (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence
    ((rlp_genJ_terminal_iff_omega E).1 hE).2 ((rlp_genJ_terminal_iff_omega B).1 hB).2 _).symm

/-- `U` of a `J`-fibrant spectrum is a level-Kan `Ω`-spectrum, BF fibrant over `U *`. -/
theorem U_fibrant {E : SymmetricSpectrum} (hE : J.rlp (terminal.from E)) :
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsLevelFibration (forgetSeq.map (terminal.from E)) ∧
      (forgetSeq.obj E).IsOmegaSpectrum ∧ seqBFFib (forgetSeq.map (terminal.from E)) :=
  ⟨((rlp_genJ_iff (terminal.from E)).1 hE).1, ((rlp_genJ_terminal_iff_omega E).1 hE).2,
    U_stableFib hE⟩

end

end StableAdams.ConnectiveComplexKTheory.SymStab
