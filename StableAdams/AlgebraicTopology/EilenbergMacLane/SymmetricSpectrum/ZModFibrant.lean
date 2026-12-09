module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PLocalFibrant
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ModLim

variable (p : ℕ) [Fact p.Prime]

theorem modPCoefficient_jpFibrant :
    (Jp p).rlp (terminal.from (coefficientSpectrum (ZMod p))) := by
  apply coefficient_jpFibrant (ZMod p) p
  intro s _ hs
  simpa only [nsmul_eq_mul] using
    (IsUnit.isUnit_iff_mulLeft_bijective.mp ((ZMod.isUnit_iff_coprime s p).2 hs))

end StableAdams.EilenbergMacLaneRingSpectrum
