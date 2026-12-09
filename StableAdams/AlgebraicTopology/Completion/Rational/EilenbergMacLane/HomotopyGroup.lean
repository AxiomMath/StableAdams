module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization of `K(V, n)`

For a commutative ring `R` and an `R`-module `V`, with `K(V, n) = U Γ(V[n])` (`KV V n`) and
`n ≥ 1`:

* `pathConnectedSpace_realization_em`: the realization `|K(V, n)|` is path connected;
* `subsingleton_homotopyGroup_realization_em`: the homotopy groups `π_j(|K(V, n)|)` at a realized
  vertex are trivial for `j ≠ n`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u w

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory KanCx StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKRational

variable {R : Type w} [CommRing R] (V : ModuleCat.{u} R)

/-! ### The realization -/

section Realization

theorem pathConnectedSpace_realization_em (n : ℕ) (hn : 0 < n) :
    PathConnectedSpace (SSet.toTop.obj (KV V n)) :=
  pathConnectedSpace_realization (zeroV (emModule V n)) (em_piZero_subsingleton V hn)

/-- The homotopy groups of `|K(V, n)|` at a realized vertex vanish away from `n`. -/
theorem subsingleton_homotopyGroup_realization_em {n : ℕ} (hn : 0 < n)
    (a : (KV V n) _⦋0⦌) {j : ℕ} (hj : j ≠ n) :
    Subsingleton (HomotopyGroup (Fin j) (SSet.toTop.obj (KV V n)) (realPt _ a)) := by
  rcases j with _ | j
  · have := pathConnectedSpace_realization_em V n hn
    exact subsingleton_homotopyGroup_zero_of_pathConnected _
  · have := em_pi_subsingleton V hj a
    exact (realPiMulEquiv (KV V n) a j).symm.injective.subsingleton

end Realization

end StableAdams.ArithmeticFractureSquare.BKCompleteness
