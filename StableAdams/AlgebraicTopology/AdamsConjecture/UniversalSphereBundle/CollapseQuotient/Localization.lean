module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.RealizedFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The basepoint of the quotient fibre

* `allZero_of_not_pos`: a block without a positive-rank index has all ranks zero;
* `qfBase`, `QFpt`: the basepoint vertex of the strict quotient fibre `QF`, the collapsed point,
  and the pointed space `|QF|`;
* `quotIncl_qfBase`: the fibre inclusion `quotIncl I A y : QF ⟶ Q` over a base vertex `y` sends the
  basepoint to the zero section at `y`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.ReducedLocalization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

theorem allZero_of_not_pos (h : ¬ Nonempty (PosIdx I A)) : ∀ t ∈ A, I t = 0 := by
  intro t ht
  by_contra hne
  exact h ⟨⟨t, ht, Nat.pos_of_ne_zero hne⟩⟩

/-! ### The pointed fibre `|QF|` -/

/-- The basepoint vertex of `QF`. -/
abbrev qfBase : quotFibre I A _⦋0⦌ := (pushout.inr (fibreW I A).ι (toPt0 I A)).app _ Untwist.v0

/-- The pointed fibre `|QF|`. -/
abbrev QFpt : PtSp.{0} := ⟨SSet.toTop.obj (quotFibre I A), vertex (qfBase I A)⟩

theorem quotIncl_qfBase (y : BB I _⦋0⦌) : (quotIncl I A y).app _ (qfBase I A) = (quotSec I A).app _ y := by
  rw [quotIncl_app, quotTriv_app_inr]
  congr 1
  rw [SSet.yonedaEquiv_symm_app]
  rw [show SSet.stdSimplex.objEquiv ((SSet.const Untwist.v0 : quotFibre I A ⟶ Δ[0]).app _ (qfBase I A)) = 𝟙 _ from
    Untwist.hom_zero_eq _ _]
  simp

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
