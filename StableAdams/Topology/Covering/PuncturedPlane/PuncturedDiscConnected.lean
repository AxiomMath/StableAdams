module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Algebra
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The radial deformation of a punctured disc

`punct d ρ` is the punctured disc `0 < ‖z - d‖ < ρ`, and `radialH d ρ r` is its radial deformation
towards radius `r > 0`: at time `t` the point `z` moves to `d + s (z - d)`, where the scaling factor
`s = radS d r t z = 1 - t + t · min 1 (r / ‖z - d‖)` lies in `(0, 1]`.
-/

noncomputable section

open Set Topology unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B}

/-- The punctured disc `0 < ‖z - d‖ < ρ`. -/
abbrev punct (d : ℂ) (ρ : ℝ) : Set ℂ := {z | 0 < ‖z - d‖ ∧ ‖z - d‖ < ρ}

/-- The radial scaling factor towards radius `r`. -/
def radS (d : ℂ) (r : ℝ) (t : I) (z : ℂ) : ℝ := 1 - t + t * min 1 (r / ‖z - d‖)

lemma radS_pos {d : ℂ} {r : ℝ} (hr : 0 < r) (t : I) {z : ℂ} (hz : 0 < ‖z - d‖) : 0 < radS d r t z := by
  unfold radS
  have h1 : 0 < min 1 (r / ‖z - d‖) := lt_min one_pos (div_pos hr hz)
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; simp
  · nlinarith [mul_pos h h1]

lemma radS_le_one {d : ℂ} {r : ℝ} (t : I) (z : ℂ) : radS d r t z ≤ 1 := by
  unfold radS
  have h1 : min 1 (r / ‖z - d‖) ≤ 1 := min_le_left _ _
  have ht0 := t.2.1
  nlinarith

lemma norm_radial (d : ℂ) (r : ℝ) (t : I) (z : ℂ) (hpos : 0 ≤ radS d r t z) :
    ‖d + ((radS d r t z : ℝ) : ℂ) * (z - d) - d‖ = radS d r t z * ‖z - d‖ := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]

/-- The radial deformation of `punct d ρ` towards radius `r`. -/
def radialH (d : ℂ) (ρ r : ℝ) (hr : 0 < r) : C(I × punct d ρ, punct d ρ) where
  toFun x := ⟨d + ((radS d r x.1 x.2.1 : ℝ) : ℂ) * (x.2.1 - d), by
    have hp := radS_pos hr x.1 x.2.2.1
    rw [Set.mem_ofPred_eq, norm_radial d r x.1 x.2.1 hp.le]
    exact ⟨mul_pos hp x.2.2.1, lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (radS_le_one _ _)) x.2.2.2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hn : Continuous fun x : I × punct d ρ => ‖x.2.1 - d‖ :=
      (continuous_subtype_val.comp continuous_snd).sub continuous_const |>.norm
    have hS : Continuous fun x : I × punct d ρ => radS d r x.1 x.2.1 := by
      unfold radS
      refine (continuous_const.fun_sub (continuous_subtype_val.comp continuous_fst)).fun_add
        ((continuous_subtype_val.comp continuous_fst).fun_mul (continuous_const.min ?_))
      exact continuous_const.div hn fun x => (x.2.2.1).ne'
    exact continuous_const.add ((Complex.continuous_ofReal.comp hS).mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
