module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Smooth convex functions with prescribed slopes

* `primST x = ∫₀ˣ smoothTransition`: smooth, convex, zero on `(-∞, 0]`, with derivative
  `smoothTransition`.
* `chiC c b t = ∑ⱼ cⱼ primST (t - (b + j))`: a locally finite sum. For `c ≥ 0` it is smooth, convex,
  nondecreasing and zero on `(-∞, b]`, and `deriv (chiC c b) t ≥ cⱼ` once `t ≥ b + j + 1`.

These are the convex functions `χ` of Hörmander's exhaustion argument (Theorem 4.2.2).
-/

open Set Filter Topology Real
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace RDom

lemma deriv_smoothTransition_of_nonpos {x : ℝ} (hx : x ≤ 0) : deriv smoothTransition x = 0 := by
  have hmin : IsLocalMin smoothTransition x := Eventually.of_forall fun y => by
    rw [smoothTransition.zero_of_nonpos hx]; exact smoothTransition.nonneg y
  exact IsLocalMin.deriv_eq_zero hmin

lemma deriv_smoothTransition_of_one_le {x : ℝ} (hx : 1 ≤ x) : deriv smoothTransition x = 0 := by
  have hmax : IsLocalMax smoothTransition x := Eventually.of_forall fun y => by
    rw [smoothTransition.one_of_one_le hx]; exact smoothTransition.le_one y
  exact IsLocalMax.deriv_eq_zero hmax

lemma continuous_deriv_smoothTransition : Continuous (deriv smoothTransition) :=
  (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

/-- `smoothTransition` has bounded derivative. -/
lemma exists_bound_deriv_smoothTransition : ∃ C, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_smoothTransition.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases h0 : x ≤ 0
  · rw [deriv_smoothTransition_of_nonpos h0]; simp
  by_cases h1 : 1 ≤ x
  · rw [deriv_smoothTransition_of_one_le h1]; simp
  rw [not_le] at h0 h1
  exact (hC x ⟨h0.le, h1.le⟩).trans (le_max_left _ _)

/-- The primitive of `smoothTransition`. -/
noncomputable def primST (x : ℝ) : ℝ := ∫ τ in (0 : ℝ)..x, smoothTransition τ

lemma hasDerivAt_primST (x : ℝ) : HasDerivAt primST (smoothTransition x) x :=
  (smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_primST : deriv primST = smoothTransition :=
  funext fun x => (hasDerivAt_primST x).deriv

lemma differentiable_primST : Differentiable ℝ primST := fun x =>
  (hasDerivAt_primST x).differentiableAt

lemma contDiff_primST : ContDiff ℝ ∞ primST :=
  contDiff_infty_iff_deriv.2 ⟨differentiable_primST, by rw [deriv_primST]; exact smoothTransition.contDiff⟩

lemma primST_of_nonpos {x : ℝ} (hx : x ≤ 0) : primST x = 0 := by
  rw [primST, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => ?_]
  · simp
  · have : τ ≤ 0 := by
      rw [uIcc_of_ge hx] at hτ; exact hτ.2
    exact smoothTransition.zero_of_nonpos this

/-- The locally finite sum `∑ⱼ cⱼ primST (t - (b + j))`. -/
noncomputable def chiC (c : ℕ → ℝ) (b t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌊t - b⌋₊ + 1), c j * primST (t - (b + j))

lemma chiC_eq_sum (c : ℕ → ℝ) (b : ℝ) {t : ℝ} {N : ℕ} (hN : ⌊t - b⌋₊ + 1 ≤ N) :
    chiC c b t = ∑ j ∈ Finset.range N, c j * primST (t - (b + j)) := by
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  have h1 : t - b < (⌊t - b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊t - b⌋₊ + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
  push_cast at h2
  rw [primST_of_nonpos (by linarith), mul_zero]

/-- The number of terms that suffices near `t₀`. -/
noncomputable def chiN (b t₀ : ℝ) : ℕ := ⌊|t₀ - b| + 1⌋₊ + 1

lemma chiN_le {b t₀ t : ℝ} (ht : t < t₀ + 1) : ⌊t - b⌋₊ + 1 ≤ chiN b t₀ := by
  unfold chiN
  have : ⌊t - b⌋₊ ≤ ⌊|t₀ - b| + 1⌋₊ :=
    Nat.floor_le_floor (by linarith [le_abs_self (t₀ - b)])
  omega

lemma chiC_eventuallyEq (c : ℕ → ℝ) (b t₀ : ℝ) :
    chiC c b =ᶠ[𝓝 t₀] fun t => ∑ j ∈ Finset.range (chiN b t₀), c j * primST (t - (b + j)) := by
  filter_upwards [Iio_mem_nhds (show t₀ < t₀ + 1 by linarith)] with t ht
  exact chiC_eq_sum c b (chiN_le ht)

lemma contDiff_chiC (c : ℕ → ℝ) (b : ℝ) : ContDiff ℝ ∞ (chiC c b) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ (chiC_eventuallyEq c b t₀)
  refine ContDiff.contDiffAt ?_
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_primST.comp
    (contDiff_id.sub contDiff_const))

lemma hasDerivAt_sum_primST (c : ℕ → ℝ) (b : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (fun t => ∑ j ∈ Finset.range N, c j * primST (t - (b + j)))
      (∑ j ∈ Finset.range N, c j * smoothTransition (t - (b + j))) t := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact ((hasDerivAt_primST _).comp_sub_const t (b + j)).const_mul (c j)

lemma deriv_chiC_eventuallyEq (c : ℕ → ℝ) (b t₀ : ℝ) :
    deriv (chiC c b) =ᶠ[𝓝 t₀]
      fun t => ∑ j ∈ Finset.range (chiN b t₀), c j * smoothTransition (t - (b + j)) := by
  filter_upwards [(chiC_eventuallyEq c b t₀).eventuallyEq_nhds] with t ht
  rw [ht.deriv_eq]
  exact (hasDerivAt_sum_primST c b _ t).deriv

lemma deriv_chiC (c : ℕ → ℝ) (b t : ℝ) :
    deriv (chiC c b) t =
      ∑ j ∈ Finset.range (chiN b t), c j * smoothTransition (t - (b + j)) :=
  (deriv_chiC_eventuallyEq c b t).self_of_nhds

lemma deriv_chiC_nonneg {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (b t : ℝ) : 0 ≤ deriv (chiC c b) t := by
  rw [deriv_chiC]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (smoothTransition.nonneg _)

lemma le_deriv_chiC {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (b : ℝ) {j : ℕ} {t : ℝ}
    (ht : b + j + 1 ≤ t) : c j ≤ deriv (chiC c b) t := by
  rw [deriv_chiC]
  have hj : j ∈ Finset.range (chiN b t) := by
    rw [Finset.mem_range]
    unfold chiN
    have h1 : (j : ℝ) < |t - b| + 1 := by linarith [le_abs_self (t - b)]
    have h2 : j < ⌊|t - b| + 1⌋₊ + 1 := by
      have := Nat.floor_le_floor (R := ℝ) (le_of_lt h1)
      rw [Nat.floor_natCast] at this
      omega
    exact h2
  have hterm : c j * smoothTransition (t - (b + j)) = c j := by
    rw [smoothTransition.one_of_one_le (by linarith), mul_one]
  rw [← hterm]
  exact Finset.single_le_sum (f := fun j => c j * smoothTransition (t - (b + j)))
    (fun i _ => mul_nonneg (hc i) (smoothTransition.nonneg _)) hj

lemma deriv2_chiC_nonneg {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (b t : ℝ) :
    0 ≤ deriv (deriv (chiC c b)) t := by
  rw [(deriv_chiC_eventuallyEq c b t).deriv_eq]
  have hmono : Monotone fun t' => ∑ j ∈ Finset.range (chiN b t),
      c j * smoothTransition (t' - (b + j)) := fun x y hxy =>
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) (hc j)
  exact hmono.deriv_nonneg

lemma chiC_of_le {c : ℕ → ℝ} {b t : ℝ} (ht : t ≤ b) : chiC c b t = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [primST_of_nonpos (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith), mul_zero]

end RDom

end StableAdams.EtaleHomotopyType
