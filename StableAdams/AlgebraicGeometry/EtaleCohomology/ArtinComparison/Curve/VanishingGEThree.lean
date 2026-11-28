module

public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ball index over pairwise far-apart balls

Let `c : X → ℂ` be continuous, let `a : Fin n → ℂ` satisfy `2 ε ≤ ‖a i - a j‖` for `i ≠ j`, and let
`S ⊆ X` be mapped by `c` into the union of the balls `B(a j, ε)`. Then `ballIdx` assigns to a point
`x` of `S` the unique index `j` with `c x ∈ B(a j, ε)` (`ball_uniq`, `ballIdx_eq`), and it is
continuous (`continuous_ballIdx`).
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (k : Type) [Field k]

section balls

variable {X : Type} [TopologicalSpace X] (c : X → ℂ) (hc : Continuous c) {n : ℕ} (a : Fin n → ℂ) {ε : ℝ}
  (hsep : ∀ i j, i ≠ j → 2 * ε ≤ ‖a i - a j‖) (S : Set X) (hS : ∀ x ∈ S, ∃ j, c x ∈ Metric.ball (a j) ε)

omit [TopologicalSpace X] in
include hsep in
lemma ball_uniq {x : X} {i j : Fin n} (hi : c x ∈ Metric.ball (a i) ε) (hj : c x ∈ Metric.ball (a j) ε) :
    i = j := by
  by_contra hne
  have h := hsep i j hne
  rw [Metric.mem_ball, dist_eq_norm] at hi hj
  have : ‖a i - a j‖ < 2 * ε := by
    calc ‖a i - a j‖ = ‖(c x - a j) - (c x - a i)‖ := by congr 1; ring
      _ ≤ ‖c x - a j‖ + ‖c x - a i‖ := norm_sub_le _ _
      _ < 2 * ε := by linarith
  linarith

/-- The index of the ball containing a point. -/
def ballIdx (x : S) : Fin n := Classical.choose (hS x.1 x.2)

omit [TopologicalSpace X] in
lemma ballIdx_spec (x : S) : c x.1 ∈ Metric.ball (a (ballIdx c a S hS x)) ε :=
  Classical.choose_spec (hS x.1 x.2)

omit [TopologicalSpace X] in
include hsep in
lemma ballIdx_eq {x : S} {j : Fin n} : ballIdx c a S hS x = j ↔ c x.1 ∈ Metric.ball (a j) ε :=
  ⟨fun h => h ▸ ballIdx_spec c a S hS x, fun h => ball_uniq c a hsep (ballIdx_spec c a S hS x) h⟩

include hc hsep in
lemma continuous_ballIdx : Continuous (ballIdx c a S hS) := by
  refine continuous_discrete_rng.2 fun j => ?_
  have : ballIdx c a S hS ⁻¹' {j} = Subtype.val ⁻¹' (c ⁻¹' Metric.ball (a j) ε) := by
    ext x; exact ballIdx_eq c a hsep S hS
  rw [this]; exact (Metric.isOpen_ball.preimage hc).preimage continuous_subtype_val

end balls

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
