module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section
namespace StableAdams.DisjointBasepointAdjunction

instance fromZero_level_mono (B : Spectrum.{0}) (n : ℕ) :
    Mono (toSSet.map ((fromZero B).f n)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  intro a b _
  exact @Subsingleton.elim PUnit.{1} inferInstance a b

end StableAdams.DisjointBasepointAdjunction
