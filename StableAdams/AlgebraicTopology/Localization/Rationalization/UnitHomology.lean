module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.Good
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem isRatHomologyEquiv_ratCompletionUnit (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) :
    IsRatHomologyEquiv (ratCompletionUnit K) := by
  apply (isRatGood_iff_of_isRatHomologyEquiv (ratLoc K x) x
    (isRatHomologyEquiv_ratLoc K x h0 h1)).2
  exact isRatHomologyEquiv_of_isWeakEquivalence _
    (weq_ratCompletionUnit_LQ K x h0 h1)

end StableAdams.RankOneFiberDegree
