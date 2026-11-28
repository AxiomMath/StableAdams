module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Degree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Picard
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Piecewise-linear interpolation of paths and the disk as a quotient of `I × I`

* `hat m i`, `node m i`, **`plL γ m`**: the piecewise-linear interpolation of a path `γ : I → E` at the nodes `i/m`
  (`sum_hat`: the hats form a partition of unity on `I`; `plL_mem_span`: on each cell the interpolation lies in the
  real span of two node values; `plL_close`: it is uniformly close to `γ` for fine meshes);
* the disk as a quotient of `I × I` by `(r, t) ↦ r e^{-2πit}` (`qD`, `isQuotientMap_qD`, `qD_eq`).
-/

noncomputable section

open Function Topology
open scoped unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open Wind

/-! ### Piecewise-linear interpolation -/

/-- The hat function at node `i` of mesh `1/m`. -/
def hat (m i : ℕ) (t : ℝ) : ℝ := max 0 (1 - |(m : ℝ) * t - i|)

theorem hat_nonneg (m i : ℕ) (t : ℝ) : 0 ≤ hat m i t := le_max_left _ _

theorem continuous_hat (m i : ℕ) : Continuous (hat m i) := by unfold hat; fun_prop

/-- The node `i / m ∈ I`. -/
def node (m i : ℕ) : I := Set.projIcc 0 1 zero_le_one ((i : ℝ) / m)

theorem node_val {m i : ℕ} (hi : i ≤ m) (hm : 0 < m) : (node m i : ℝ) = i / m := by
  unfold node
  rw [Set.projIcc_of_mem]
  exact ⟨by positivity, by rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast hi⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The PL interpolation. -/
def plL (γ : C(I, E)) (m : ℕ) : C(I, E) :=
  ⟨fun t => ∑ i ∈ Finset.range (m + 1), hat m i t • γ (node m i), by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_hat m i).comp continuous_subtype_val).smul continuous_const⟩

/-- The cell index `⌊m t⌋`. -/
def cell (m : ℕ) (t : I) : ℕ := ⌊(m : ℝ) * t⌋₊

theorem cell_spec (m : ℕ) (t : I) : (cell m t : ℝ) ≤ m * t ∧ (m : ℝ) * t < cell m t + 1 :=
  ⟨Nat.floor_le (by have := t.2.1; positivity), Nat.lt_floor_add_one _⟩

theorem cell_le (m : ℕ) (t : I) : cell m t ≤ m := by
  have h := (cell_spec m t).1
  have : (m : ℝ) * t ≤ m := by have := t.2.2; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact_mod_cast h.trans this

theorem hat_eq_zero (m : ℕ) (t : I) {i : ℕ} (hi : i ≠ cell m t) (hi' : i ≠ cell m t + 1) : hat m i t = 0 := by
  obtain ⟨h1, h2⟩ := cell_spec m t
  unfold hat
  refine max_eq_left ?_
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · have : (i : ℝ) + 1 ≤ cell m t := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : cell m t + 1 < i := lt_of_le_of_ne h (Ne.symm hi')
    have : (cell m t : ℝ) + 2 ≤ i := by exact_mod_cast this
    rw [abs_of_nonpos (by linarith)]; linarith

theorem hat_cell (m : ℕ) (t : I) : hat m (cell m t) t = 1 - ((m : ℝ) * t - cell m t) := by
  obtain ⟨h1, h2⟩ := cell_spec m t
  unfold hat
  rw [abs_of_nonneg (by linarith)]
  exact max_eq_right (by linarith)

theorem hat_cell_succ (m : ℕ) (t : I) : hat m (cell m t + 1) t = (m : ℝ) * t - cell m t := by
  obtain ⟨h1, h2⟩ := cell_spec m t
  unfold hat
  push_cast
  rw [abs_of_nonpos (by linarith)]
  rw [max_eq_right (by linarith)]; ring

theorem hat_cell_succ_out (m : ℕ) (t : I) (h : cell m t + 1 ∉ Finset.range (m + 1)) :
    hat m (cell m t + 1) t = 0 := by
  rw [hat_cell_succ]
  have hc : cell m t = m := by
    have := cell_le m t; rw [Finset.mem_range] at h; omega
  have h1 := (cell_spec m t).1
  have : (m : ℝ) * t ≤ m := by have := t.2.2; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [hc] at h1 ⊢; linarith

/-- Any sum against the hats reduces to the two cell nodes. -/
theorem sum_hat_cell {M : Type} [AddCommMonoid M] [Module ℝ M] (m : ℕ) (t : I) (v : ℕ → M) :
    ∑ i ∈ Finset.range (m + 1), hat m i t • v i =
      hat m (cell m t) t • v (cell m t) + hat m (cell m t + 1) t • v (cell m t + 1) := by
  refine Finset.sum_eq_add _ _ (by omega) (fun i _ hi => by rw [hat_eq_zero m t hi.1 hi.2, zero_smul])
    (fun h => absurd (Finset.mem_range.2 (by have := cell_le m t; omega)) h)
    (fun h => by rw [hat_cell_succ_out m t h, zero_smul])

theorem sum_hat (m : ℕ) (t : I) : ∑ i ∈ Finset.range (m + 1), hat m i t = 1 := by
  have := sum_hat_cell m t (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hat_cell, hat_cell_succ]; ring

theorem plL_apply (γ : C(I, E)) (m : ℕ) (t : I) :
    plL γ m t = hat m (cell m t) t • γ (node m (cell m t)) + hat m (cell m t + 1) t • γ (node m (cell m t + 1)) :=
  sum_hat_cell m t _

theorem plL_mem_span (γ : C(I, E)) (m : ℕ) (t : I) :
    plL γ m t ∈ Submodule.span ℝ {γ (node m (cell m t)), γ (node m (cell m t + 1))} := by
  rw [plL_apply]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem hat_pos_close {m i : ℕ} {t : I} (h : hat m i t ≠ 0) : |(m : ℝ) * t - i| < 1 := by
  by_contra h'
  push Not at h'
  exact h (max_eq_left (by linarith))

/-- **The PL interpolation is uniformly close for fine meshes.** -/
theorem plL_close (γ : C(I, E)) {δ η : ℝ} (hη : 0 < η)
    (hγ : ∀ a b : I, dist a b < η → dist (γ a) (γ b) < δ) {m : ℕ} (hm : 0 < m) (hmη : 1 / (m : ℝ) < η)
    (t : I) : ‖plL γ m t - γ t‖ < δ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have e : plL γ m t - γ t = ∑ i ∈ Finset.range (m + 1), hat m i t • (γ (node m i) - γ t) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, sum_hat, one_smul]; rfl
  rw [e]
  have hterm : ∀ i ∈ Finset.range (m + 1), hat m i t ≠ 0 → ‖γ (node m i) - γ t‖ < δ := fun i hi h0 => by
    have hc := hat_pos_close h0
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [← dist_eq_norm]
    refine hγ _ _ ?_
    rw [Subtype.dist_eq, node_val hi' hm, Real.dist_eq]
    have : |(i : ℝ) / m - t| = |(m : ℝ) * t - i| / m := by
      rw [show (i : ℝ) / m - t = -((m * t - i) / m) by field_simp; ring, abs_neg, abs_div, abs_of_pos hmr]
    rw [this, div_lt_iff₀ hmr]
    calc |(m : ℝ) * t - i| < 1 := hc
      _ = 1 / m * m := by field_simp
      _ < η * m := by gcongr
  calc ‖∑ i ∈ Finset.range (m + 1), hat m i t • (γ (node m i) - γ t)‖
      ≤ ∑ i ∈ Finset.range (m + 1), hat m i t * ‖γ (node m i) - γ t‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [norm_smul, Real.norm_of_nonneg (hat_nonneg _ _ _)]
    _ < ∑ i ∈ Finset.range (m + 1), hat m i t * δ := by
        refine Finset.sum_lt_sum (fun i hi => ?_) ⟨cell m t, Finset.mem_range.2 (Nat.lt_succ_of_le (cell_le m t)), ?_⟩
        · by_cases h0 : hat m i t = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hterm i hi h0).le (hat_nonneg _ _ _)
        · have hpos : 0 < hat m (cell m t) t := by
            rw [hat_cell]; have := (cell_spec m t).2; linarith
          exact mul_lt_mul_of_pos_left (hterm _ (Finset.mem_range.2 (Nat.lt_succ_of_le (cell_le m t)))
            hpos.ne') hpos
    _ = δ := by rw [← Finset.sum_mul, sum_hat, one_mul]

theorem plL_zero (γ : C(I, E)) {m : ℕ} (hm : 0 < m) : plL γ m 0 = γ 0 := by
  have hc : cell m 0 = 0 := by simp [cell]
  rw [plL_apply, hat_cell, hat_cell_succ, hc]
  simp only [Set.Icc.coe_zero, mul_zero, Nat.cast_zero, sub_zero, one_smul, zero_smul, add_zero]
  congr 1
  exact Subtype.ext (by rw [node_val (Nat.zero_le _) hm]; simp)

theorem plL_one (γ : C(I, E)) {m : ℕ} (hm : 0 < m) : plL γ m 1 = γ 1 := by
  have hc : cell m 1 = m := by simp [cell]
  rw [plL_apply, hat_cell, hat_cell_succ, hc]
  simp only [Set.Icc.coe_one, mul_one, sub_self, sub_zero, one_smul, zero_smul, add_zero]
  congr 1
  exact Subtype.ext (by rw [node_val le_rfl hm, div_self (by exact_mod_cast hm.ne')]; rfl)

/-! ### The disk as a quotient of `I × I` -/

theorem qD_mem (p : I × I) : ((p.1 : ℝ) : ℂ) * ((wN p.2 : Dk) : ℂ) ∈ Dk := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_wN, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg p.1.2.1]
  exact p.1.2.2

/-- `(r, t) ↦ r e^{-2πit}`. -/
def qD : C(I × I, Dk) := ⟨fun p => ⟨_, qD_mem p⟩, Continuous.subtype_mk
  ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_wN.comp continuous_snd))) _⟩

theorem qD_surjective : Surjective qD := by
  rintro ⟨z, hz⟩
  by_cases h0 : z = 0
  · exact ⟨(0, 0), Subtype.ext (by simp [qD, h0])⟩
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hw : (z / ‖z‖ : ℂ) ∈ Dk := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, norm_norm, div_self hn]
    obtain ⟨t, ht⟩ := qN_surjective ⟨⟨_, hw⟩, by
      change ‖(z / ‖z‖ : ℂ)‖ = 1
      rw [norm_div, Complex.norm_real, norm_norm, div_self hn]⟩
    have ht' : ((wN t : Dk) : ℂ) = z / ‖z‖ := congrArg (fun w => ((w : circ) : Dk).1) ht
    have hz' := hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    refine ⟨(⟨‖z‖, norm_nonneg _, hz'⟩, t), Subtype.ext ?_⟩
    change ((‖z‖ : ℝ) : ℂ) * ((wN t : Dk) : ℂ) = z
    rw [ht', mul_div_cancel₀ _ (by exact_mod_cast hn)]

theorem isQuotientMap_qD : IsQuotientMap qD := IsQuotientMap.of_surjective_continuous qD_surjective qD.continuous

theorem qD_eq {p p' : I × I} (h : qD p = qD p') :
    p.1 = p'.1 ∧ ((p.1 : ℝ) = 0 ∨ wN p.2 = wN p'.2) := by
  have h' : ((p.1 : ℝ) : ℂ) * ((wN p.2 : Dk) : ℂ) = ((p'.1 : ℝ) : ℂ) * ((wN p'.2 : Dk) : ℂ) :=
    congrArg Subtype.val h
  have hr : (p.1 : ℝ) = p'.1 := by
    have := congrArg norm h'
    rw [norm_mul, norm_mul, norm_wN, norm_wN, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg p.1.2.1, abs_of_nonneg p'.1.2.1] at this
    exact this
  refine ⟨Subtype.ext hr, ?_⟩
  by_cases h0 : (p.1 : ℝ) = 0
  · exact Or.inl h0
  · right
    rw [← hr] at h'
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast h0) h')

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
