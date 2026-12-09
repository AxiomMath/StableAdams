module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cofibrant replacement preserves `p`-local equivalences

`Q_map_WJp`: the functorial cofibrant replacement `Q` sends `p`-local equivalences (`WJp p`) to
`p`-local equivalences.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomotopicalAlgebra

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.SSetW

/-- `Q` preserves `p`-local equivalences. -/
theorem Q_map_WJp (p : ℕ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (hf : WJp p f) : WJp p (Q.map f) := by
  have sq : Q.map f ≫ qN.app E' = qN.app E ≫ f := qN.naturality f
  have h1 : WJp p (Q.map f ≫ qN.app E') := by
    rw [sq]; exact (WJp p).comp_mem _ _ (levelW_le_WJp p _ (qN_levelW E)) hf
  exact (WJp p).of_postcomp _ _ (levelW_le_WJp p _ (qN_levelW E')) h1

end StableAdams.SmashingLocalization
