module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.EvaluationEqualizer
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.E2Collapse
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyLowDegree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology convergence for the rational completion

`epi_homologyMap_ratCompletionUnit_iff`: for every simplicial set `Y` and every `n`, the rational
completion unit `Y ⟶ ℚ_∞ Y` is onto on `H_n(−; ℚ)` iff `H_n(ev₀ : ℚ_∞ Y ⟶ A_ℚ Y; ℚ)` is injective
(the `ULift ℚ` instance of `epi_homologyMap_completionUnit_iff_mono_totEv0`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SphereDegree

/-- `H_n(u; ℚ)` is onto iff `H_n(ev₀; ℚ)` is injective (`R = ULift ℚ` instance). -/
theorem epi_homologyMap_ratCompletionUnit_iff (Y : SSet.{u}) (n : ℕ) :
    Epi (SSet.homologyMap (ratCompletionUnit Y) QMod.{u} n) ↔
      Mono (SSet.homologyMap (totEv0 (resolution AQ.{u} Y)) QMod.{u} n) :=
  epi_homologyMap_completionUnit_iff_mono_totEv0 Qu.{u} Y n

end StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence
