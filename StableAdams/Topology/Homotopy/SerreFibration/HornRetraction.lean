module

public import StableAdams.Topology.Homotopy.SerreFibration.Basic
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Cube.SimplexCube
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological horns are retracts of the simplex

The horn `{w ∈ Δ^{n+1} | ∃ j ≠ i, w j = 0}` is a retract of the topological simplex, via
`w ↦ w − μ(w) v` with `μ(w) = min_{j ≠ i} w j` and `v j = 1` for `j ≠ i`, `v i = −(n + 1)`.
Hence Serre fibrations have the right lifting property against horn inclusions.
-/

open scoped unitInterval
open Set

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

/-- The topological horn `Λ^{n+1}_i ⊆ Δ^{n+1}`. -/
def hornSet (n : ℕ) (i : Fin (n + 2)) : Set (stdSimplex ℝ (Fin (n + 2))) :=
  {w | ∃ j ≠ i, w j = 0}

namespace horn

variable {n : ℕ} (i : Fin (n + 2))

theorem erase_nonempty : (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩

/-- `μ(w) = min_{j ≠ i} w j`. -/
def μ (w : Fin (n + 2) → ℝ) : ℝ := (Finset.univ.erase i).inf' (erase_nonempty i) w

theorem continuous_μ : Continuous (μ i) := by
  have : μ i = (Finset.univ.erase i).inf' (erase_nonempty i)
      fun j (w : Fin (n + 2) → ℝ) => w j := by
    funext w; simp [μ, Finset.inf'_apply]
  rw [this]
  exact Continuous.finset_inf' _ fun j _ => continuous_apply j

theorem μ_le (w : Fin (n + 2) → ℝ) {j : Fin (n + 2)} (hj : j ≠ i) : μ i w ≤ w j :=
  Finset.inf'_le _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)

theorem exists_eq_μ (w : Fin (n + 2) → ℝ) : ∃ j ≠ i, w j = μ i w := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (erase_nonempty i) w
  exact ⟨j, (Finset.mem_erase.1 hj).1, h.symm⟩

theorem μ_nonneg (w : stdSimplex ℝ (Fin (n + 2))) : 0 ≤ μ i w :=
  (Finset.le_inf'_iff _ _).2 fun j _ => w.2.1 j

theorem μ_eq_zero {w : stdSimplex ℝ (Fin (n + 2))} (hw : w ∈ hornSet n i) : μ i w = 0 := by
  obtain ⟨j, hj, h0⟩ := hw
  refine le_antisymm ?_ (μ_nonneg i w)
  have := μ_le i (w : Fin (n + 2) → ℝ) hj
  exact this.trans (le_of_eq h0)

open Classical in
/-- The direction `v`, written as `v j = 1 − [j = i] (n + 2)`. -/
def v (j : Fin (n + 2)) : ℝ := 1 - if j = i then ((n : ℝ) + 2) else 0

theorem sum_v : ∑ j, v i j = 0 := by
  classical
  simp only [v, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

theorem v_of_ne {j : Fin (n + 2)} (hj : j ≠ i) : v i j = 1 := by simp [v, hj]

theorem v_self : v i i = -((n : ℝ) + 1) := by simp [v]; ring

/-- The retraction of the simplex onto the horn. -/
def retraction : C(stdSimplex ℝ (Fin (n + 2)), hornSet n i) :=
  ⟨fun w => ⟨⟨fun j => w j - μ i w * v i j, by
      constructor
      · intro j
        by_cases hj : j = i
        · subst hj
          change 0 ≤ w j - μ j w * v j j
          rw [v_self]
          have := μ_nonneg j w
          have : 0 ≤ w j := w.2.1 j
          have : (0 : ℝ) ≤ n := n.cast_nonneg
          nlinarith
        · change 0 ≤ w j - μ i w * v i j
          rw [v_of_ne i hj, mul_one, sub_nonneg]
          exact μ_le i _ hj
      · change ∑ j, (w j - μ i w * v i j) = 1
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_v, mul_zero, sub_zero]
        exact w.2.2⟩, by
      obtain ⟨j, hj, h⟩ := exists_eq_μ i w
      refine ⟨j, hj, ?_⟩
      change w j - μ i w * v i j = 0
      rw [v_of_ne i hj, mul_one]
      exact sub_eq_zero.2 h⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    have h1 : Continuous fun w : stdSimplex ℝ (Fin (n + 2)) => (w : Fin (n + 2) → ℝ) :=
      continuous_subtype_val
    have h2 := (continuous_μ i).comp h1
    exact ((continuous_apply j).comp h1).sub (h2.mul continuous_const)⟩

theorem retraction_apply {w : stdSimplex ℝ (Fin (n + 2))} (hw : w ∈ hornSet n i) :
    (retraction i w : stdSimplex ℝ (Fin (n + 2))) = w := by
  apply Subtype.ext
  funext j
  change w j - μ i w * v i j = w j
  rw [μ_eq_zero i hw, zero_mul, sub_zero]

end horn

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : C(E, B)}

/-- (S6) Serre fibrations have the right lifting property against topological horn inclusions. -/
theorem IsSerre.hasRLPSet_hornSet (hq : IsSerre q) (n : ℕ) (i : Fin (n + 2)) :
    HasRLPSet (hornSet n i) q := by
  obtain ⟨φ, -⟩ := StableAdams.GammaSpaceHomotopyTheory.SimplexCube.exists_simplexCubeHomeo (n := n + 1)
  exact hq.hasRLPSet_of_retraction φ (horn.retraction i) fun w hw => horn.retraction_apply i hw

end StableAdams.GammaSpaceHomotopyTheory.Serre
