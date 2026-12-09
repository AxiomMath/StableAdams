module

public import StableAdams.Topology.Homotopy.Cube.SimplexCube
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The closed unit ball (sup norm) and the standard simplex as pairs

`ballSimplex n : closedBall (0 : Fin n → ℝ) 1 ≃ₜ stdSimplex ℝ (Fin (n + 1))`, carrying the open ball
onto the interior points (all barycentric coordinates positive). On `Fin n → ℝ` the ball is
for the sup norm, i.e. the cube `[-1, 1]ⁿ`, which is the model Mathlib's classical
`Topology.CWComplex` uses for cells.
-/

open Set Metric Topology

namespace StableAdams.GammaSpaceHomotopyTheory

namespace RealizationCW

variable (n : ℕ)

lemma mem_closedBall_iff {x : Fin n → ℝ} :
    x ∈ closedBall (0 : Fin n → ℝ) 1 ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs, abs_le]

lemma mem_ball_iff {x : Fin n → ℝ} :
    x ∈ ball (0 : Fin n → ℝ) 1 ↔ ∀ i, -1 < x i ∧ x i < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  simp only [Real.norm_eq_abs, abs_lt]

lemma ballCube_mem (x : closedBall (0 : Fin n → ℝ) 1) (i : Fin n) :
    (x.1 i + 1) / 2 ∈ unitInterval := by
  have := ((mem_closedBall_iff n).1 x.2) i
  constructor <;> linarith

lemma ballCube_inv_mem (z : Fin n → unitInterval) :
    (fun i => 2 * (z i : ℝ) - 1) ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall_iff]
  intro i
  have h0 := (z i).2.1
  have h1 := (z i).2.2
  constructor <;> linarith

/-- The affine identification of `[-1,1]ⁿ` with `Iⁿ`. -/
noncomputable def ballCube : closedBall (0 : Fin n → ℝ) 1 ≃ₜ (Fin n → unitInterval) where
  toFun x i := ⟨(x.1 i + 1) / 2, ballCube_mem n x i⟩
  invFun z := ⟨fun i => 2 * (z i : ℝ) - 1, ballCube_inv_mem n z⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp only
    ring
  right_inv z := by
    funext i
    apply Subtype.ext
    simp only
    ring
  continuous_toFun := continuous_pi fun i => Continuous.subtype_mk
    ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const) _

lemma ballCube_mem_boundary (x : closedBall (0 : Fin n → ℝ) 1) :
    ballCube n x ∈ Cube.boundary (Fin n) ↔ (x : Fin n → ℝ) ∉ ball (0 : Fin n → ℝ) 1 := by
  rw [mem_ball_iff]
  have hx := (mem_closedBall_iff n).1 x.2
  simp only [Cube.boundary, mem_ofPred_eq, not_forall]
  constructor
  · rintro ⟨i, h | h⟩
    · refine ⟨i, fun h' => ?_⟩
      have := congrArg Subtype.val h
      change (x.1 i + 1) / 2 = 0 at this
      linarith [h'.1]
    · refine ⟨i, fun h' => ?_⟩
      have := congrArg Subtype.val h
      change (x.1 i + 1) / 2 = 1 at this
      linarith [h'.2]
  · rintro ⟨i, h⟩
    refine ⟨i, ?_⟩
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · left
      apply Subtype.ext
      change (x.1 i + 1) / 2 = 0
      have := (hx i).1
      have : x.1 i = -1 := le_antisymm h this
      rw [this]; norm_num
    · right
      apply Subtype.ext
      change (x.1 i + 1) / 2 = 1
      have : x.1 i = 1 := le_antisymm (hx i).2 h
      rw [this]; norm_num

/-- A chosen homeomorphism of pairs `(Δⁿ, ∂Δⁿ) ≅ (Iⁿ, ∂Iⁿ)`. -/
noncomputable def simplexCube : stdSimplex ℝ (Fin (n + 1)) ≃ₜ (Fin n → unitInterval) :=
  (SimplexCube.exists_simplexCubeHomeo n).choose

lemma simplexCube_mem_boundary (x : stdSimplex ℝ (Fin (n + 1))) :
    simplexCube n x ∈ Cube.boundary (Fin n) ↔ ∃ j, x.1 j = 0 :=
  (SimplexCube.exists_simplexCubeHomeo n).choose_spec x

/-- The closed sup-norm unit ball is homeomorphic to the standard simplex. -/
noncomputable def ballSimplex : closedBall (0 : Fin n → ℝ) 1 ≃ₜ stdSimplex ℝ (Fin (n + 1)) :=
  (ballCube n).trans (simplexCube n).symm

/-- The open ball corresponds exactly to the interior points of the simplex. -/
lemma ballSimplex_pos_iff (x : closedBall (0 : Fin n → ℝ) 1) :
    (∀ j, 0 < (ballSimplex n x).1 j) ↔ (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := by
  rw [← not_iff_not, ← ballCube_mem_boundary]
  have : ballCube n x = simplexCube n (ballSimplex n x) := by
    simp [ballSimplex]
  rw [this, simplexCube_mem_boundary]
  simp only [not_forall, not_lt]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, le_antisymm hj ((ballSimplex n x).2.1 j)⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.le⟩

lemma ballSimplex_symm_mem_ball (w : stdSimplex ℝ (Fin (n + 1))) (hw : ∀ j, 0 < w.1 j) :
    ((ballSimplex n).symm w : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := by
  rw [← ballSimplex_pos_iff, Homeomorph.apply_symm_apply]
  exact hw

/-- The coordinatewise retraction of `ℝⁿ` onto `[-1, 1]ⁿ`. -/
noncomputable def clamp (x : Fin n → ℝ) : closedBall (0 : Fin n → ℝ) 1 :=
  ⟨fun i => max (-1) (min 1 (x i)), by
    rw [mem_closedBall_iff]
    intro i
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clamp : Continuous (clamp n) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.max (continuous_const.min (continuous_apply i))) _

lemma clamp_of_mem {x : Fin n → ℝ} (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    clamp n x = ⟨x, hx⟩ := by
  apply Subtype.ext
  funext i
  have := ((mem_closedBall_iff n).1 hx) i
  change max (-1) (min 1 (x i)) = x i
  rw [min_eq_right this.2, max_eq_right this.1]

end RealizationCW

end StableAdams.GammaSpaceHomotopyTheory
