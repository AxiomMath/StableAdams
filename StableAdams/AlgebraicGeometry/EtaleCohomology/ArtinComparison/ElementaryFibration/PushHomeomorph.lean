module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Push homeomorphisms of the plane moving finitely many points

The topological core of the local triviality of
`(V × ℂ) ∖ D → V` for a finite étale multisection `D` (the fibre structure of affine elementary fibrations).

For centres `c : Fin n → ℂ`, a radius `r > 0` and displacements `w : Fin n → ℂ`:

* `bump r a z = max 0 (1 - ‖z - a‖ / r)` and `push c r w z = z + ∑ᵢ bump r (cᵢ) z • wᵢ`;
* `push_center`: if the centres are `r`-separated, `push` moves `cᵢ` to `cᵢ + wᵢ`;
* if `∑ ‖wᵢ‖ ≤ r / 2`, `y ↦ z - ∑ bump • w` is a `1/2`-contraction; its fixed point `invPush` inverts `push`
  (`push_invPush`, `invPush_push`);
* **`dist_invPush_le`**, **`continuousOn_invPush`**: the inverse is jointly Lipschitz in `(w, z)`;
* **`pushHomeo`**: for admissible `w`, `push c r w` is a homeomorphism of `ℂ`.
-/

noncomputable section

open NNReal

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n : ℕ} (c : Fin n → ℂ) (r : ℝ)

/-- The tent function of radius `r` at `a`. -/
def bump (a z : ℂ) : ℝ := max 0 (1 - ‖z - a‖ / r)

lemma bump_nonneg (a z : ℂ) : 0 ≤ bump r a z := le_max_left _ _

lemma bump_le_one (hr : 0 < r) (a z : ℂ) : bump r a z ≤ 1 :=
  max_le zero_le_one (by have := div_nonneg (norm_nonneg (z - a)) hr.le; linarith)

lemma abs_bump_sub (hr : 0 < r) (a z z' : ℂ) : |bump r a z - bump r a z'| ≤ ‖z - z'‖ / r := by
  unfold bump
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [show (1 - ‖z - a‖ / r) - (1 - ‖z' - a‖ / r) = (‖z' - a‖ - ‖z - a‖) / r by ring, abs_div,
    abs_of_pos hr]
  gcongr
  calc |‖z' - a‖ - ‖z - a‖| ≤ ‖(z' - a) - (z - a)‖ := abs_norm_sub_norm_le _ _
    _ = ‖z - z'‖ := by rw [show (z' - a) - (z - a) = -(z - z') by ring, norm_neg]

/-- The displacement field. -/
def pushG (w : Fin n → ℂ) (z : ℂ) : ℂ := ∑ i, (bump r (c i) z : ℂ) * w i

/-- The push map. -/
def push (w : Fin n → ℂ) (z : ℂ) : ℂ := z + pushG c r w z

lemma norm_pushG_sub (hr : 0 < r) (w : Fin n → ℂ) (z z' : ℂ) :
    ‖pushG c r w z - pushG c r w z'‖ ≤ (∑ i, ‖w i‖) / r * ‖z - z'‖ := by
  unfold pushG
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc |bump r (c i) z - bump r (c i) z'| * ‖w i‖ ≤ ‖z - z'‖ / r * ‖w i‖ :=
        mul_le_mul_of_nonneg_right (abs_bump_sub r hr _ _ _) (norm_nonneg _)
    _ = ‖w i‖ / r * ‖z - z'‖ := by ring

lemma norm_pushG_param (hr : 0 < r) (w w' : Fin n → ℂ) (z : ℂ) :
    ‖pushG c r w z - pushG c r w' z‖ ≤ ∑ i, ‖w i - w' i‖ := by
  unfold pushG
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg r _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (bump_le_one r hr _ _)

/-- Admissible displacements. -/
def Adm (w : Fin n → ℂ) : Prop := 0 < r ∧ ∑ i, ‖w i‖ ≤ r / 2

/-- The contraction whose fixed point inverts `push`. -/
def contr (w : Fin n → ℂ) (z : ℂ) : ℂ → ℂ := fun y => z - pushG c r w y

lemma contracting_contr {w : Fin n → ℂ} (hw : Adm r w) (z : ℂ) :
    ContractingWith (1 / 2) (contr c r w z) := by
  refine ⟨by rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_pushG_sub c r hw.1 w y' y
  have hK : (∑ i, ‖w i‖) / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hw.1]; linarith [hw.2]
  calc ‖contr c r w z y - contr c r w z y'‖ = ‖pushG c r w y' - pushG c r w y‖ := by
        unfold contr; congr 1; ring
    _ ≤ (∑ i, ‖w i‖) / r * ‖y' - y‖ := h
    _ ≤ 1 / 2 * ‖y - y'‖ := by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖y - y'‖ := by norm_num

open Classical in
/-- The inverse push (the identity off the admissible set). -/
def invPush (w : Fin n → ℂ) (z : ℂ) : ℂ :=
  if hw : Adm r w then ContractingWith.fixedPoint (contr c r w z) (contracting_contr c r hw z) else z

lemma invPush_spec {w : Fin n → ℂ} (hw : Adm r w) (z : ℂ) :
    invPush c r w z = ContractingWith.fixedPoint (contr c r w z) (contracting_contr c r hw z) := by
  classical
  unfold invPush
  exact dite_eq_left hw

theorem push_invPush {w : Fin n → ℂ} (hw : Adm r w) (z : ℂ) : push c r w (invPush c r w z) = z := by
  rw [invPush_spec c r hw]
  have hfix := (contracting_contr c r hw z).fixedPoint_isFixedPt
  set y := ContractingWith.fixedPoint (contr c r w z) (contracting_contr c r hw z)
  have : y = z - pushG c r w y := hfix.symm
  unfold push
  linear_combination this

theorem invPush_push {w : Fin n → ℂ} (hw : Adm r w) (y : ℂ) : invPush c r w (push c r w y) = y := by
  rw [invPush_spec c r hw]
  symm
  apply (contracting_contr c r hw _).fixedPoint_unique
  change push c r w y - pushG c r w y = y
  unfold push; ring

/-- **The inverse is jointly Lipschitz.** -/
theorem dist_invPush_le {w w' : Fin n → ℂ} (hw : Adm r w) (hw' : Adm r w') (z z' : ℂ) :
    dist (invPush c r w z) (invPush c r w' z') ≤ 2 * (‖z - z'‖ + ∑ i, ‖w i - w' i‖) := by
  rw [invPush_spec c r hw, invPush_spec c r hw']
  have h := (contracting_contr c r hw z).dist_fixedPoint_fixedPoint_of_dist_le' (contr c r w' z')
    (contracting_contr c r hw z).fixedPoint_isFixedPt (contracting_contr c r hw' z').fixedPoint_isFixedPt
    (C := ‖z - z'‖ + ∑ i, ‖w i - w' i‖) (fun y => by
      rw [dist_eq_norm]
      unfold contr
      calc ‖z - pushG c r w y - (z' - pushG c r w' y)‖ = ‖(z - z') - (pushG c r w y - pushG c r w' y)‖ := by
            congr 1; ring
        _ ≤ ‖z - z'‖ + ‖pushG c r w y - pushG c r w' y‖ := norm_sub_le _ _
        _ ≤ ‖z - z'‖ + ∑ i, ‖w i - w' i‖ := by gcongr; exact norm_pushG_param c r hw.1 w w' y)
  have h2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h2] at h
  calc _ ≤ (‖z - z'‖ + ∑ i, ‖w i - w' i‖) / (1 - 1 / 2) := h
    _ = 2 * (‖z - z'‖ + ∑ i, ‖w i - w' i‖) := by ring

lemma continuous_bump (hr : 0 < r) (a : ℂ) : Continuous (bump r a) :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const r))

/-- **`push` is jointly continuous.** -/
theorem continuous_push (hr : 0 < r) : Continuous fun p : (Fin n → ℂ) × ℂ => push c r p.1 p.2 := by
  unfold push pushG
  refine continuous_snd.add (continuous_finsetSum _ fun i _ => ?_)
  exact (Complex.continuous_ofReal.comp ((continuous_bump r hr (c i)).comp continuous_snd)).mul
    ((continuous_apply i).comp continuous_fst)

/-- **The inverse push is jointly continuous on admissible displacements.** -/
theorem continuousOn_invPush :
    ContinuousOn (fun p : (Fin n → ℂ) × ℂ => invPush c r p.1 p.2) {p | Adm r p.1} := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / (2 * (n + 1)), by positivity, fun q hq hd => ?_⟩
  have hb := dist_invPush_le c r hq hp q.2 p.2
  have hz : ‖q.2 - p.2‖ ≤ dist q p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hwi : ∀ i, ‖q.1 i - p.1 i‖ ≤ dist q p := fun i => by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist q.1 p.1 i).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
  have hsum : ∑ i, ‖q.1 i - p.1 i‖ ≤ n * dist q p := by
    calc ∑ i, ‖q.1 i - p.1 i‖ ≤ ∑ _i : Fin n, dist q p := Finset.sum_le_sum fun i _ => hwi i
      _ = n * dist q p := by simp
  calc dist (invPush c r q.1 q.2) (invPush c r p.1 p.2) ≤ 2 * (‖q.2 - p.2‖ + ∑ i, ‖q.1 i - p.1 i‖) := hb
    _ ≤ 2 * (dist q p + n * dist q p) := by gcongr
    _ = 2 * (n + 1) * dist q p := by ring
    _ < 2 * (n + 1) * (ε / (2 * (n + 1))) := by gcongr
    _ = ε := by field_simp

/-- **The push homeomorphism.** -/
def pushHomeo {w : Fin n → ℂ} (hw : Adm r w) : ℂ ≃ₜ ℂ where
  toFun := push c r w
  invFun := invPush c r w
  left_inv := invPush_push c r hw
  right_inv := push_invPush c r hw
  continuous_toFun := ((continuous_push c r hw.1).comp (continuous_const.prodMk continuous_id) :)
  continuous_invFun := (continuousOn_invPush c r).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ => hw

/-- **`push` moves each centre by its displacement** (for `r`-separated centres). -/
theorem push_center (hr : 0 < r) (hsep : ∀ i j, i ≠ j → r ≤ ‖c i - c j‖) (w : Fin n → ℂ) (i : Fin n) :
    push c r w (c i) = c i + w i := by
  unfold push pushG
  rw [Finset.sum_eq_single i]
  · simp [bump]
  · intro j _ hji
    have : bump r (c j) (c i) = 0 := by
      unfold bump
      refine max_eq_left ?_
      have := hsep i j (Ne.symm hji)
      rw [sub_nonpos, le_div_iff₀ hr, one_mul]; exact this
    simp [this]
  · simp

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
