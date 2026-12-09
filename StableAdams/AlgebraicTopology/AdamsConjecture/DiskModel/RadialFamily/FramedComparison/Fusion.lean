module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.FusionReindexing
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coordinates of the iterated concatenation are a bijection

`concatIdx_surjective`, `gradeN_succ_eq_sum`, **`concatIdx_bijective`**: the coordinates of the
iterated concatenation are a bijection `Fin (gradeN + 1) ≃ Σ_b Fin (e b + 1)`.
-/

open Topology MulOpposite Matrix unitInterval CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

theorem concatIdx_surjective : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ), Function.Surjective (concatIdx n e)
  | 0, _, ⟨b, j⟩ => by
    obtain rfl : b = 0 := Fin.fin_one_eq_zero b
    exact ⟨j, rfl⟩
  | n + 1, e, ⟨b, j⟩ => by
    induction b using Fin.cases with
    | zero => exact ⟨Fin.castAdd (gradeN n (Fin.tail e) + 1) j, concatIdx_castAdd n e j⟩
    | succ b' =>
      obtain ⟨k, hk⟩ := concatIdx_surjective n (Fin.tail e) ⟨b', j⟩
      refine ⟨Fin.natAdd (e 0 + 1) k, ?_⟩
      rw [concatIdx_natAdd, hk]

theorem gradeN_succ_eq_sum : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ), gradeN n e + 1 = ∑ b, (e b + 1)
  | 0, e => by rw [Fin.sum_univ_one]; rfl
  | n + 1, e => by
    rw [Fin.sum_univ_succ, ← show ∑ b : Fin (n + 1), (Fin.tail e b + 1) = ∑ b : Fin (n + 1), (e b.succ + 1) from rfl,
      ← gradeN_succ_eq_sum n (Fin.tail e)]
    show e 0 + 1 + gradeN n (Fin.tail e) + 1 = _
    omega

/-- **The coordinates of the iterated concatenation are a bijection.** -/
theorem concatIdx_bijective (n : ℕ) (e : Fin (n + 1) → ℕ) : Function.Bijective (concatIdx n e) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨concatIdx_surjective n e, ?_⟩
  rw [Fintype.card_fin, Fintype.card_sigma, gradeN_succ_eq_sum]
  simp

end StableAdams.ArithmeticFractureSquare.Coherent
