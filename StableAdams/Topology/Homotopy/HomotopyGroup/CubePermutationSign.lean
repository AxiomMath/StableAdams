module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Swapping cube coordinates acts on homotopy groups by inversion

In Mathlib's cube model `π_N X x = Ω^N X x / ∼` (`HomotopyGroup`), reindexing a generalized loop
along a permutation `e` of the coordinates (`GenLoop.congr`) induces a map on classes.

* `rotCube i j θ`: the sup-norm-preserving rotation of the `(i, j)` coordinate plane of the cube
  about its centre (`v ↦ R_θ v · ‖v‖_∞ / ‖R_θ v‖_∞`), continuous in `(θ, y)`, carrying the boundary into
  the boundary; at `θ = 0` it is the identity and at `θ = π/2` it is `(y_i, y_j) ↦ (1 - y_j, y_i)`;
* **`congr_swap_eq_inv`**: for `i ≠ j`, `[p ∘ swap(i, j)] = [p]⁻¹` (the rotation homotopy joins `p` to
  the reversal along `j` of the swapped loop, and Mathlib `inv_spec`);
* `congr_mul`, `congr_one`: reindexing is compatible with products of permutations and with the
  identity.
-/

open unitInterval Topology Filter
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.CubeSwap

/-! ### The planar sup-norm rotation -/

/-- The sup norm of `(a, b)`. -/
def mx (a b : ℝ) : ℝ := max |a| |b|

/-- First rotated coordinate. -/
def ra (θ a b : ℝ) : ℝ := Real.cos θ * a - Real.sin θ * b

/-- Second rotated coordinate. -/
def rb (θ a b : ℝ) : ℝ := Real.sin θ * a + Real.cos θ * b

/-- The rescaling factor `‖(a,b)‖_∞ / ‖R_θ (a,b)‖_∞` (zero at the origin). -/
def sc (θ a b : ℝ) : ℝ := mx a b / mx (ra θ a b) (rb θ a b)

/-- First coordinate of the sup-norm rotation. -/
def F1 (θ a b : ℝ) : ℝ := ra θ a b * sc θ a b

/-- Second coordinate of the sup-norm rotation. -/
def F2 (θ a b : ℝ) : ℝ := rb θ a b * sc θ a b

lemma mx_nonneg (a b : ℝ) : 0 ≤ mx a b := le_max_of_le_left (abs_nonneg a)

lemma mx_eq_zero {a b : ℝ} (h : mx a b = 0) : a = 0 ∧ b = 0 := by
  have ha : |a| ≤ 0 := h ▸ le_max_left _ _
  have hb : |b| ≤ 0 := h ▸ le_max_right _ _
  exact ⟨abs_nonpos_iff.1 ha, abs_nonpos_iff.1 hb⟩

lemma ra_sq_add_rb_sq (θ a b : ℝ) : ra θ a b ^ 2 + rb θ a b ^ 2 = a ^ 2 + b ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [ra, rb]
  nlinarith [h]

lemma sc_nonneg (θ a b : ℝ) : 0 ≤ sc θ a b := div_nonneg (mx_nonneg _ _) (mx_nonneg _ _)

lemma mx_mul (u v s : ℝ) (hs : 0 ≤ s) : mx (u * s) (v * s) = mx u v * s := by
  simp only [mx, abs_mul, abs_of_nonneg hs]
  exact (max_mul_of_nonneg _ _ hs).symm

/-- The sup-norm rotation preserves the sup norm. -/
lemma mx_F (θ a b : ℝ) : mx (F1 θ a b) (F2 θ a b) = mx a b := by
  rw [F1, F2, mx_mul _ _ _ (sc_nonneg θ a b), sc]
  by_cases h : mx (ra θ a b) (rb θ a b) = 0
  · obtain ⟨h1, h2⟩ := mx_eq_zero h
    have hs := ra_sq_add_rb_sq θ a b
    rw [h1, h2] at hs
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [h, ha, hb]; simp [mx]
  · exact mul_div_cancel₀ _ h

lemma abs_F1_le (θ a b : ℝ) : |F1 θ a b| ≤ mx a b := mx_F θ a b ▸ le_max_left _ _

lemma abs_F2_le (θ a b : ℝ) : |F2 θ a b| ≤ mx a b := mx_F θ a b ▸ le_max_right _ _

lemma F1_zero (a b : ℝ) : F1 0 a b = a := by
  simp only [F1, sc, ra, rb, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  by_cases h : mx a b = 0
  · rw [(mx_eq_zero h).1]; simp
  · rw [div_self h, mul_one]

lemma F2_zero (a b : ℝ) : F2 0 a b = b := by
  simp only [F2, sc, ra, rb, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  by_cases h : mx a b = 0
  · rw [(mx_eq_zero h).2]; simp
  · rw [div_self h, mul_one]

lemma mx_neg_swap (a b : ℝ) : mx (-b) a = mx a b := by simp only [mx, abs_neg, max_comm]

lemma F1_pi_div_two (a b : ℝ) : F1 (Real.pi / 2) a b = -b := by
  simp only [F1, sc, ra, rb, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
    add_zero]
  rw [mx_neg_swap]
  by_cases h : mx a b = 0
  · rw [(mx_eq_zero h).2]; simp
  · rw [div_self h, mul_one]

lemma F2_pi_div_two (a b : ℝ) : F2 (Real.pi / 2) a b = a := by
  simp only [F2, sc, ra, rb, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
    add_zero]
  rw [mx_neg_swap]
  by_cases h : mx a b = 0
  · rw [(mx_eq_zero h).1]; simp
  · rw [div_self h, mul_one]

lemma continuous_mx : Continuous fun v : ℝ × ℝ × ℝ => mx v.2.1 v.2.2 := by
  unfold mx; fun_prop

lemma continuous_ra : Continuous fun v : ℝ × ℝ × ℝ => ra v.1 v.2.1 v.2.2 := by
  unfold ra; fun_prop

lemma continuous_rb : Continuous fun v : ℝ × ℝ × ℝ => rb v.1 v.2.1 v.2.2 := by
  unfold rb; fun_prop

lemma continuous_mxr : Continuous fun v : ℝ × ℝ × ℝ => mx (ra v.1 v.2.1 v.2.2) (rb v.1 v.2.1 v.2.2) := by
  unfold mx; exact (continuous_ra.abs).max continuous_rb.abs

/-- A function bounded by `mx` and continuous off the origin plane is continuous. -/
lemma continuous_of_bound {f : ℝ × ℝ × ℝ → ℝ} (hb : ∀ v, |f v| ≤ mx v.2.1 v.2.2)
    (hc : ∀ v : ℝ × ℝ × ℝ, mx v.2.1 v.2.2 ≠ 0 → ContinuousAt f v) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases h : mx v.2.1 v.2.2 = 0
  · have hv : f v = 0 := abs_nonpos_iff.1 (h ▸ hb v)
    rw [ContinuousAt, hv]
    refine squeeze_zero_norm (fun w => (Real.norm_eq_abs _).le.trans (hb w)) ?_
    have := continuous_mx.tendsto v
    rwa [h] at this
  · exact hc v h

lemma continuousAt_sc (v : ℝ × ℝ × ℝ) (h : mx v.2.1 v.2.2 ≠ 0) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ => sc w.1 w.2.1 w.2.2) v := by
  have hne : mx (ra v.1 v.2.1 v.2.2) (rb v.1 v.2.1 v.2.2) ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := mx_eq_zero h0
    have hs := ra_sq_add_rb_sq v.1 v.2.1 v.2.2
    rw [h1, h2] at hs
    have ha : v.2.1 = 0 := by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]
    have hb : v.2.2 = 0 := by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]
    exact h (by rw [ha, hb]; simp [mx])
  exact continuous_mx.continuousAt.div continuous_mxr.continuousAt hne

lemma continuous_F1 : Continuous fun v : ℝ × ℝ × ℝ => F1 v.1 v.2.1 v.2.2 :=
  continuous_of_bound (fun v => abs_F1_le _ _ _) fun v h =>
    continuous_ra.continuousAt.mul (continuousAt_sc v h)

lemma continuous_F2 : Continuous fun v : ℝ × ℝ × ℝ => F2 v.1 v.2.1 v.2.2 :=
  continuous_of_bound (fun v => abs_F2_le _ _ _) fun v h =>
    continuous_rb.continuousAt.mul (continuousAt_sc v h)

lemma continuous_F1' {α : Type*} [TopologicalSpace α] {f g h : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun v => F1 (f v) (g v) (h v) :=
  (continuous_F1.comp (hf.prodMk (hg.prodMk hh))).congr fun _ => rfl

lemma continuous_F2' {α : Type*} [TopologicalSpace α] {f g h : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun v => F2 (f v) (g v) (h v) :=
  (continuous_F2.comp (hf.prodMk (hg.prodMk hh))).congr fun _ => rfl

/-! ### The rotation of the cube in the `(i, j)` plane -/

variable {N : Type*} [DecidableEq N] (i j : N)

/-- Clamp a real number into the unit interval. -/
def clamp (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

lemma continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

lemma clamp_coe (t : I) : clamp (t : ℝ) = t := Set.projIcc_val zero_le_one t

/-- The centred coordinates. -/
def ca (y : I^N) : ℝ := (y i : ℝ) - 1 / 2

/-- **The sup-norm rotation of the cube in the `(i, j)` plane.** -/
def rotCube (θ : ℝ) (y : I^N) : I^N := fun k =>
  if k = i then clamp (1 / 2 + F1 θ (ca i y) (ca j y))
  else if k = j then clamp (1 / 2 + F2 θ (ca i y) (ca j y)) else y k

lemma continuous_rotCube : Continuous fun v : ℝ × I^N => rotCube i j v.1 v.2 := by
  refine continuous_pi fun k => ?_
  have hi' : Continuous fun v : ℝ × I^N => ca i v.2 := by unfold ca; fun_prop
  have hj' : Continuous fun v : ℝ × I^N => ca j v.2 := by unfold ca; fun_prop
  have h1 : Continuous fun v : ℝ × I^N => clamp (1 / 2 + F1 v.1 (ca i v.2) (ca j v.2)) :=
    continuous_clamp.comp (continuous_const.add (continuous_F1' continuous_fst hi' hj'))
  have h2 : Continuous fun v : ℝ × I^N => clamp (1 / 2 + F2 v.1 (ca i v.2) (ca j v.2)) :=
    continuous_clamp.comp (continuous_const.add (continuous_F2' continuous_fst hi' hj'))
  have h3 : Continuous fun v : ℝ × I^N => v.2 k := (continuous_apply k).comp continuous_snd
  by_cases hi : k = i
  · have e : (fun v : ℝ × I^N => rotCube i j v.1 v.2 k) =
        fun v => clamp (1 / 2 + F1 v.1 (ca i v.2) (ca j v.2)) := by
      funext v; simp only [rotCube, hi, ite_true]
    rw [e]; exact h1
  · by_cases hj : k = j
    · have e : (fun v : ℝ × I^N => rotCube i j v.1 v.2 k) =
          fun v => clamp (1 / 2 + F2 v.1 (ca i v.2) (ca j v.2)) := by
        subst hj; funext v; simp only [rotCube, hi, ite_true, ite_false]
      rw [e]; exact h2
    · have e : (fun v : ℝ × I^N => rotCube i j v.1 v.2 k) = fun v => v.2 k := by
        funext v; simp only [rotCube, hi, hj, ite_false]
      rw [e]; exact h3

lemma ca_abs_le (y : I^N) (k : N) : |ca k y| ≤ 1 / 2 := by
  rw [ca, abs_le]
  constructor <;> linarith [(y k).2.1, (y k).2.2]

lemma rotCube_zero (y : I^N) : rotCube i j 0 y = y := by
  funext k
  by_cases hi : k = i
  · subst hi; simp only [rotCube, ite_true, F1_zero, ca]
    rw [show (1 : ℝ) / 2 + ((y k : ℝ) - 1 / 2) = y k by ring, clamp_coe]
  · by_cases hj : k = j
    · subst hj; simp only [rotCube, hi, ite_false, ite_true, F2_zero, ca]
      rw [show (1 : ℝ) / 2 + ((y k : ℝ) - 1 / 2) = y k by ring, clamp_coe]
    · simp only [rotCube, hi, hj, ite_false]

lemma rotCube_pi_div_two (hij : i ≠ j) (y : I^N) :
    rotCube i j (Real.pi / 2) y = fun k => if k = i then σ (y j) else if k = j then y i else y k := by
  funext k
  by_cases hi : k = i
  · subst hi; simp only [rotCube, ite_true, F1_pi_div_two, ca]
    rw [show (1 : ℝ) / 2 + -((y j : ℝ) - 1 / 2) = ((σ (y j) : I) : ℝ) by
      rw [coe_symm_eq]; ring, clamp_coe]
  · by_cases hj : k = j
    · subst hj; simp only [rotCube, hi, ite_false, ite_true, F2_pi_div_two, ca]
      rw [show (1 : ℝ) / 2 + ((y i : ℝ) - 1 / 2) = y i by ring, clamp_coe]
    · simp only [rotCube, hi, hj, ite_false]

lemma clamp_eq_of_abs (r : ℝ) (h : |r| = 1 / 2) : clamp (1 / 2 + r) = 0 ∨ clamp (1 / 2 + r) = 1 := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h with h1 | h1
  · right; apply Subtype.ext
    rw [h1, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, clamp, Set.projIcc_right]; rfl
  · left; apply Subtype.ext
    rw [h1, show (1 : ℝ) / 2 + -(1 / 2) = 0 by norm_num, clamp, Set.projIcc_left]; rfl

/-- The rotation carries the boundary into the boundary. -/
lemma rotCube_boundary (hij : i ≠ j) (θ : ℝ) {y : I^N} (hy : y ∈ Cube.boundary N) :
    rotCube i j θ y ∈ Cube.boundary N := by
  obtain ⟨k, hk⟩ := hy
  by_cases hk' : k = i ∨ k = j
  · have hm : mx (ca i y) (ca j y) = 1 / 2 := by
      have hk2 : |ca k y| = 1 / 2 := by
        rcases hk with h | h <;> rw [ca, h] <;> norm_num
      refine le_antisymm (max_le (ca_abs_le y i) (ca_abs_le y j)) ?_
      rcases hk' with h | h <;> subst h
      · exact hk2 ▸ le_max_left _ _
      · exact hk2 ▸ le_max_right _ _
    have hF := mx_F θ (ca i y) (ca j y)
    rw [hm] at hF
    rcases le_total |F1 θ (ca i y) (ca j y)| |F2 θ (ca i y) (ca j y)| with h | h
    · have h2 : |F2 θ (ca i y) (ca j y)| = 1 / 2 := by rw [← hF, mx, max_eq_right h]
      refine ⟨j, ?_⟩
      simp only [rotCube, hij.symm, ite_false, ite_true]
      exact clamp_eq_of_abs _ h2
    · have h1 : |F1 θ (ca i y) (ca j y)| = 1 / 2 := by rw [← hF, mx, max_eq_left h]
      refine ⟨i, ?_⟩
      simp only [rotCube, ite_true]
      exact clamp_eq_of_abs _ h1
  · push Not at hk'
    refine ⟨k, ?_⟩
    simp only [rotCube, hk'.1, hk'.2, ite_false]
    exact hk

/-! ### The swap acts by inversion -/

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The rotation homotopy of the cube, `t ↦ R_{tπ/2}`. -/
lemma continuous_rotC_aux : Continuous fun v : I × I^N => rotCube i j ((v.1 : ℝ) * (Real.pi / 2)) v.2 := by
  have hθ : Continuous fun v : I × I^N => ((v.1 : ℝ) * (Real.pi / 2), v.2) := by fun_prop
  exact ((continuous_rotCube i j).comp hθ).congr fun _ => rfl

def rotC : C(I × I^N, I^N) :=
  ⟨fun v => rotCube i j ((v.1 : ℝ) * (Real.pi / 2)) v.2, continuous_rotC_aux i j⟩

lemma rotC_apply (v : I × I^N) : rotC i j v = rotCube i j ((v.1 : ℝ) * (Real.pi / 2)) v.2 := rfl

/-- The rotation homotopy from `p` to the `j`-reversal of the swapped loop. -/
def rotHomotopy (hij : i ≠ j) (p : Ω^ N X x) :
    ContinuousMap.HomotopyRel p.1 (GenLoop.symmAt j (GenLoop.congr x (Equiv.swap i j) p)).1
      (Cube.boundary N) where
  toContinuousMap := p.1.comp (rotC i j)
  map_zero_left y := by
    rw [ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply, rotC_apply, Set.Icc.coe_zero, zero_mul, rotCube_zero]
  map_one_left y := by
    rw [ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply, rotC_apply, Set.Icc.coe_one, one_mul, rotCube_pi_div_two i j hij]
    show _ = ((GenLoop.symmAt j (GenLoop.congr x (Equiv.swap i j) p)) : (N → I) → X) y
    rw [GenLoop.symmAt, GenLoop.coe_copy]
    show p.1 _ = p.1 _
    congr 1
    funext m
    by_cases hi : m = i
    · subst hi; simp [Equiv.swap_apply_left]
    · by_cases hj : m = j
      · subst hj; simp [Equiv.swap_apply_right, hi, hij]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  prop' t y hy := by
    have h1 : p.1 (rotC i j (t, y)) = x :=
      GenLoop.boundary p _ (rotCube_boundary i j hij _ hy)
    have h2 : p.1 y = x := GenLoop.boundary p _ hy
    exact h1.trans h2.symm

/-- The class of a generalized loop. -/
def cls (p : Ω^ N X x) : HomotopyGroup N X x := ⟦p⟧

/-- **Swapping two cube coordinates acts on `π_N` by inversion.** -/
theorem congr_swap_eq_inv [Nonempty N] (hij : i ≠ j) (p : Ω^ N X x) :
    cls (GenLoop.congr x (Equiv.swap i j) p) = (cls p)⁻¹ := by
  have h : cls p = cls (GenLoop.symmAt j (GenLoop.congr x (Equiv.swap i j) p)) :=
    Quotient.sound ⟨rotHomotopy i j hij p⟩
  have hinv : (cls (GenLoop.congr x (Equiv.swap i j) p))⁻¹ =
      cls (GenLoop.symmAt j (GenLoop.congr x (Equiv.swap i j) p)) := HomotopyGroup.inv_spec
  rw [h, ← hinv, inv_inv]

/-- Reindexing composes. -/
lemma congr_mul (f g : Equiv.Perm N) (p : Ω^ N X x) :
    GenLoop.congr x (f * g) p = GenLoop.congr x f (GenLoop.congr x g p) := by
  ext t; rfl

lemma congr_one (p : Ω^ N X x) : GenLoop.congr x (1 : Equiv.Perm N) p = p := by
  ext t; rfl

end StableAdams.ConnectiveComplexKTheory.SymStab.CubeSwap
