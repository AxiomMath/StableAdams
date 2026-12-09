module

public import StableAdams.Geometry.Manifold.PontryaginThom.Generator
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Analytic local bubbles at a regular zero

This module isolates the quantitative local argument used to replace a smooth
map by its derivative near an isolated regular zero.  After rescaling the
source, a uniform first-order remainder estimate keeps the straight
interpolation uniformly away from zero on an outer annulus.  A further target
gain sends that annulus to the southern plateau of `diagonalGeneratorMap`, so
the compactified interpolation pastes continuously to the constant south-pole
map outside the protected ball.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Filter Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The source-rescaled form of a map near `q`. -/
def rescaledLocalMap (f : D → D) (q : D) (r : ℝ) (x : D) : D :=
  r⁻¹ • f (q + r • x)

/-- Straight interpolation between the rescaled nonlinear map and its linear
derivative. -/
def localLinearInterpolation (f : D → D) (q : D) (L : D →L[ℝ] D)
    (r : ℝ) (t : I) (x : D) : D :=
  (1 - (t : ℝ)) • rescaledLocalMap f q r x + (t : ℝ) • L x

@[simp] theorem localLinearInterpolation_zero
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r : ℝ) (x : D) :
    localLinearInterpolation f q L r 0 x = rescaledLocalMap f q r x := by
  simp [localLinearInterpolation]

@[simp] theorem localLinearInterpolation_one
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r : ℝ) (x : D) :
    localLinearInterpolation f q L r 1 x = L x := by
  simp [localLinearInterpolation]

/-- The target gain used to force the protected annulus into the southern
plateau. -/
def localBubbleGain (c : ℝ) : ℝ := 2 / c

theorem localBubbleGain_pos {c : ℝ} (hc : 0 < c) :
    0 < localBubbleGain c := by
  exact div_pos (by norm_num) hc

/-- The compactified interpolation before pasting to the south pole. -/
def localBubbleCore (f : D → D) (q : D) (L : D →L[ℝ] D)
    (r c : ℝ) (t : I) (x : D) : UnitSphere E :=
  diagonalGeneratorMap d
    (localBubbleGain c • localLinearInterpolation f q L r t x)

/-- The protected local bubble.  It agrees with the compactified map on the
closed unit ball and is the south pole outside. -/
def localBubbleMap (f : D → D) (q : D) (L : D →L[ℝ] D)
    (r c : ℝ) (t : I) (x : D) : UnitSphere E :=
  if ‖x‖ ≤ 1 then localBubbleCore f q L r c t x else southPole d

@[simp] theorem localBubbleMap_of_norm_le
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (t : I) {x : D} (hx : ‖x‖ ≤ 1) :
    localBubbleMap f q L r c t x = localBubbleCore f q L r c t x := by
  simp [localBubbleMap, hx]

theorem continuous_localBubbleCore
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f) :
    Continuous fun z : I × D => localBubbleCore f q L r c z.1 z.2 := by
  apply continuous_diagonalGeneratorMap.comp
  unfold localBubbleGain localLinearInterpolation rescaledLocalMap
  fun_prop

/-! ## Quantitative differentiability estimates -/

/-- The Fréchet remainder is uniformly bounded by any prescribed positive
multiple of the displacement on a sufficiently small ball. -/
theorem exists_ball_norm_fderiv_remainder_le
    {f : D → D} {q : D} {L : D →L[ℝ] D}
    (hf : HasFDerivAt f L q) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ y ∈ ball q δ,
      ‖f y - f q - L (y - q)‖ ≤ a * ‖y - q‖ := by
  exact eventually_nhds_iff_ball.mp (hf.isLittleO.bound ha)

/-- The rescaling radius in the first-order estimate can be required to lie
below any prescribed positive upper bound. -/
theorem exists_rescaledLocalMap_sub_fderiv_le_lt
    {f : D → D} {q : D} {L : D →L[ℝ] D}
    (hf0 : f q = 0) (hf : HasFDerivAt f L q)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∃ r > 0, r < R ∧ ∀ x : D, ‖x‖ ≤ 1 →
      ‖rescaledLocalMap f q r x - L x‖ ≤ a * ‖x‖ := by
  rcases exists_ball_norm_fderiv_remainder_le hf ha with ⟨δ, hδ, hrem⟩
  let r : ℝ := min δ R / 2
  have hmin : 0 < min δ R := lt_min hδ hR
  have hr : 0 < r := div_pos hmin (by norm_num)
  have hrδ : r < δ := by
    calc
      r ≤ δ / 2 := div_le_div_of_nonneg_right (min_le_left δ R) (by norm_num)
      _ < δ := by linarith
  have hrR : r < R := by
    calc
      r ≤ R / 2 := div_le_div_of_nonneg_right (min_le_right δ R) (by norm_num)
      _ < R := by linarith
  refine ⟨r, hr, hrR, ?_⟩
  intro x hx
  have hy : q + r • x ∈ ball q δ := by
    rw [mem_ball, dist_eq_norm]
    have hnorm : ‖q + r • x - q‖ = r * ‖x‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [hnorm]
    calc
      r * ‖x‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hx hr.le
      _ < δ := by simpa using hrδ
  have hlocal := hrem (q + r • x) hy
  have hdiff : rescaledLocalMap f q r x - L x =
      r⁻¹ • (f (q + r • x) - f q - L (q + r • x - q)) := by
    simp only [rescaledLocalMap, hf0, sub_zero, add_sub_cancel_left,
      map_smul]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  calc
    r⁻¹ * ‖f (q + r • x) - f q - L (q + r • x - q)‖ ≤
        r⁻¹ * (a * ‖q + r • x - q‖) :=
      mul_le_mul_of_nonneg_left hlocal (inv_nonneg.mpr hr.le)
    _ = a * ‖x‖ := by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      calc
        r⁻¹ * (a * (r * ‖x‖)) = (r⁻¹ * r) * (a * ‖x‖) := by ring
        _ = a * ‖x‖ := by rw [inv_mul_cancel₀ hr.ne', one_mul]

/-- An endomorphism with nonzero determinant admits a positive uniform lower
bound. -/
theorem exists_pos_mul_norm_le_of_det_ne_zero
    {L : D →L[ℝ] D} (hL : L.det ≠ 0) :
    ∃ c > 0, ∀ x : D, c * ‖x‖ ≤ ‖L x‖ := by
  let e := L.toContinuousLinearEquivOfDetNeZero hL
  have he : ∃ K, AntilipschitzWith K e := ⟨_, e.antilipschitz⟩
  rcases antilipschitzWith_iff_exists_mul_le_norm.mp he with
    ⟨c, hc, hbound⟩
  exact ⟨c, hc, fun x ↦ by simpa [e] using hbound x⟩

/-- A relative remainder bound and a lower bound for `L` give a uniform
lower bound along the whole straight interpolation. -/
theorem localLinearInterpolation_norm_lower
    {f : D → D} {q : D} {L : D →L[ℝ] D} {r a c : ℝ}
    (ha : 0 ≤ a) {x : D}
    (hL : c * ‖x‖ ≤ ‖L x‖)
    (hrem : ‖rescaledLocalMap f q r x - L x‖ ≤ a * ‖x‖)
    (t : I) :
    (c - a) * ‖x‖ ≤ ‖localLinearInterpolation f q L r t x‖ := by
  have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.property.1]
  have hdiff : localLinearInterpolation f q L r t x - L x =
      (1 - (t : ℝ)) • (rescaledLocalMap f q r x - L x) := by
    unfold localLinearInterpolation
    module
  have herr : ‖localLinearInterpolation f q L r t x - L x‖ ≤
      a * ‖x‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc
      (1 - (t : ℝ)) * ‖rescaledLocalMap f q r x - L x‖ ≤
          (1 - (t : ℝ)) * (a * ‖x‖) :=
        mul_le_mul_of_nonneg_left hrem ht0
      _ ≤ 1 * (a * ‖x‖) :=
        mul_le_mul_of_nonneg_right ht1 (mul_nonneg ha (norm_nonneg x))
      _ = a * ‖x‖ := one_mul _
  have htri : ‖L x‖ ≤ ‖localLinearInterpolation f q L r t x‖ +
      ‖localLinearInterpolation f q L r t x - L x‖ := by
    calc
      ‖L x‖ = ‖localLinearInterpolation f q L r t x -
          (localLinearInterpolation f q L r t x - L x)‖ := by
        congr 1
        abel
      _ ≤ ‖localLinearInterpolation f q L r t x‖ +
          ‖localLinearInterpolation f q L r t x - L x‖ := norm_sub_le _ _
  nlinarith [norm_nonneg x]

/-- Under the canonical half-lower-bound remainder estimate, the whole
protected annulus is sent to the south pole throughout the interpolation. -/
theorem localBubbleCore_eq_southPole_of_mem_annulus
    {f : D → D} {q : D} {L : D →L[ℝ] D} {r c : ℝ}
    (hc : 0 < c) (hL : ∀ x : D, c * ‖x‖ ≤ ‖L x‖)
    (hrem : ∀ x : D, ‖x‖ ≤ 1 →
      ‖rescaledLocalMap f q r x - L x‖ ≤ (c / 2) * ‖x‖)
    (t : I) {x : D} (hx₀ : 1 / 2 ≤ ‖x‖) (hx₁ : ‖x‖ ≤ 1) :
    localBubbleCore f q L r c t x = southPole d := by
  have hinter : (c / 2) * ‖x‖ ≤
      ‖localLinearInterpolation f q L r t x‖ := by
    convert localLinearInterpolation_norm_lower
      (a := c / 2) (c := c) (div_nonneg hc.le (by norm_num))
      (hL x) (hrem x hx₁) t using 1
    all_goals ring
  have hc4 : c / 4 ≤ ‖localLinearInterpolation f q L r t x‖ := by
    calc
      c / 4 = (c / 2) * (1 / 2) := by ring
      _ ≤ (c / 2) * ‖x‖ :=
        mul_le_mul_of_nonneg_left hx₀ (div_nonneg hc.le (by norm_num))
      _ ≤ ‖localLinearInterpolation f q L r t x‖ := hinter
  apply diagonalGeneratorMap_eq_southPole_of_norm_ge
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (localBubbleGain_pos hc)]
  calc
    1 / 2 = localBubbleGain c * (c / 4) := by
      unfold localBubbleGain
      field_simp [hc.ne']
      ring
    _ ≤ localBubbleGain c *
        ‖localLinearInterpolation f q L r t x‖ :=
      mul_le_mul_of_nonneg_left hc4 (localBubbleGain_pos hc).le

/-- The small-radius parameters may additionally be chosen with gain
denominator at most one.  This gives a convenient lower bound on the target
gain used when the bubble centre is moved. -/
theorem exists_localBubble_parameters_lt_one
    {f : D → D} {q : D} {L : D →L[ℝ] D}
    (hf0 : f q = 0) (hf : HasFDerivAt f L q) (hLdet : L.det ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ c > 0, c ≤ 1 ∧ ∃ r > 0, r < R ∧
      (∀ x : D, c * ‖x‖ ≤ ‖L x‖) ∧
      (∀ x : D, ‖x‖ ≤ 1 →
        ‖rescaledLocalMap f q r x - L x‖ ≤ (c / 2) * ‖x‖) ∧
      (∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
        localBubbleCore f q L r c t x = southPole d) := by
  rcases exists_pos_mul_norm_le_of_det_ne_zero hLdet with ⟨c₀, hc₀, hL₀⟩
  let c : ℝ := min c₀ 1
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  have hc_one : c ≤ 1 := min_le_right _ _
  have hc_le : c ≤ c₀ := min_le_left _ _
  have hL : ∀ x : D, c * ‖x‖ ≤ ‖L x‖ := by
    intro x
    exact (mul_le_mul_of_nonneg_right hc_le (norm_nonneg x)).trans (hL₀ x)
  rcases exists_rescaledLocalMap_sub_fderiv_le_lt hf0 hf
      (show 0 < c / 2 by positivity) hR with ⟨r, hr, hrR, hrem⟩
  refine ⟨c, hc, hc_one, r, hr, hrR, hL, hrem, ?_⟩
  intro t x hx₀ hx₁
  exact localBubbleCore_eq_southPole_of_mem_annulus
    hc hL hrem t hx₀ hx₁

/-! ## Continuous pasting and the protected relative homotopy -/

/-- The derivative-linear endpoint of the local bubble. -/
def derivativeLinearBubble (L : D →L[ℝ] D) (c : ℝ) (x : D) :
    UnitSphere E :=
  if ‖x‖ ≤ 1 then
    diagonalGeneratorMap d (localBubbleGain c • L x)
  else southPole d

@[simp] theorem localBubbleMap_one_eq_derivativeLinearBubble
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ) (x : D) :
    localBubbleMap f q L r c 1 x = derivativeLinearBubble L c x := by
  simp [localBubbleMap, localBubbleCore, derivativeLinearBubble]

/-- Pasting the compactified interpolation to the south pole across the unit
sphere is continuous when the compactified core is already south on that
sphere. -/
theorem continuous_localBubbleMap
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hsphere : ∀ (t : I) (x : D), ‖x‖ = 1 →
      localBubbleCore f q L r c t x = southPole d) :
    Continuous fun z : I × D => localBubbleMap f q L r c z.1 z.2 := by
  unfold localBubbleMap
  apply Continuous.if_le
  · exact continuous_localBubbleCore f q L r c hf
  · exact continuous_const
  · exact continuous_norm.comp continuous_snd
  · exact continuous_const
  · intro z hz
    exact hsphere z.1 z.2 hz

/-- The annular south-pole estimate implies that the pasted map is fixed at
the south pole on the exterior of the closed half-ball. -/
theorem localBubbleMap_eq_southPole_of_half_le
    {f : D → D} {q : D} {L : D →L[ℝ] D} {r c : ℝ}
    (hannulus : ∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c t x = southPole d)
    (t : I) {x : D} (hx : 1 / 2 ≤ ‖x‖) :
    localBubbleMap f q L r c t x = southPole d := by
  by_cases hx₁ : ‖x‖ ≤ 1
  · rw [localBubbleMap_of_norm_le f q L r c t hx₁]
    exact hannulus t x hx hx₁
  · simp [localBubbleMap, hx₁]

theorem localBubbleCore_eq_southPole_of_norm_eq_one
    {f : D → D} {q : D} {L : D →L[ℝ] D} {r c : ℝ}
    (hannulus : ∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c t x = southPole d)
    (t : I) (x : D) (hx : ‖x‖ = 1) :
    localBubbleCore f q L r c t x = southPole d :=
  hannulus t x (by rw [hx]; norm_num) (by rw [hx])

theorem continuous_localBubbleMap_of_annulus
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c t x = southPole d) :
    Continuous fun z : I × D => localBubbleMap f q L r c z.1 z.2 :=
  continuous_localBubbleMap f q L r c hf
    (localBubbleCore_eq_southPole_of_norm_eq_one hannulus)

theorem continuous_localBubbleMap_fixed
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c t x = southPole d)
    (t : I) : Continuous (localBubbleMap f q L r c t) := by
  unfold localBubbleMap
  apply Continuous.if_le
  · apply continuous_diagonalGeneratorMap.comp
    unfold localBubbleGain localLinearInterpolation rescaledLocalMap
    fun_prop
  · exact continuous_const
  · exact continuous_norm
  · exact continuous_const
  · intro x hx
    exact hannulus t x (by rw [hx]; norm_num) (by rw [hx])

/-- The protected bubble at a fixed interpolation time, bundled as a
continuous map. -/
def protectedLocalBubbleCM
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c t x = southPole d)
    (t : I) : C(D, UnitSphere E) :=
  ⟨localBubbleMap f q L r c t,
    continuous_localBubbleMap_fixed f q L r c hf hannulus t⟩

@[simp] theorem protectedLocalBubbleCM_apply
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c t x = southPole d)
    (t : I) (x : D) :
    protectedLocalBubbleCM f q L r c hf hannulus t x =
      localBubbleMap f q L r c t x := rfl

/-- The compactified nonlinear local model is homotopic, relative to the
exterior of the closed half-ball, to its derivative-linear model. -/
def protectedLocalBubbleHomotopy
    (f : D → D) (q : D) (L : D →L[ℝ] D) (r c : ℝ)
    (hf : Continuous f)
    (hannulus : ∀ (t : I) (x : D), 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 →
      localBubbleCore f q L r c t x = southPole d) :
    ContinuousMap.HomotopyRel
      (protectedLocalBubbleCM f q L r c hf hannulus 0)
      (protectedLocalBubbleCM f q L r c hf hannulus 1)
      {x : D | 1 / 2 ≤ ‖x‖} where
  toFun z := localBubbleMap f q L r c z.1 z.2
  continuous_toFun := continuous_localBubbleMap_of_annulus
    f q L r c hf hannulus
  map_zero_left x := by
    change localBubbleMap f q L r c 0 x = localBubbleMap f q L r c 0 x
    rfl
  map_one_left x := by
    change localBubbleMap f q L r c 1 x = localBubbleMap f q L r c 1 x
    rfl
  prop' t x hx := by
    change localBubbleMap f q L r c t x = localBubbleMap f q L r c 0 x
    rw [localBubbleMap_eq_southPole_of_half_le hannulus t hx,
      localBubbleMap_eq_southPole_of_half_le hannulus 0 hx]

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
