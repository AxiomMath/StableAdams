module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of open subsets of real normed spaces are cofibrations
-/

open Set Metric Topology Filter unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

namespace PointNDR

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : V}

/-- Radial maps `q ↦ a + k q • (g q - a)` with coefficient in `[0, 1]` are continuous at points
sent to `a`, and wherever the coefficient is continuous. -/
lemma continuousAt_radial {X : Type*} [TopologicalSpace X] {g : X → V} {k : X → ℝ} {p : X}
    (hk : ∀ q, 0 ≤ k q ∧ k q ≤ 1) (hg : ContinuousAt g p) (h : g p = a ∨ ContinuousAt k p) :
    ContinuousAt (fun q => a + k q • (g q - a)) p := by
  rcases h with h | h
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hg' : Tendsto (fun q => ‖g q - a‖) (𝓝 p) (𝓝 0) := by
      have : Tendsto (fun q => ‖g q - a‖) (𝓝 p) (𝓝 ‖g p - a‖) := (hg.sub continuousAt_const).norm
      rwa [h, sub_self, norm_zero] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hg'
    rw [h, sub_self, smul_zero, add_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hk q).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hk q).2
  · exact continuousAt_const.add (h.smul (hg.sub continuousAt_const))

lemma norm_radial_sub_le (k : ℝ) (hk : 0 ≤ k ∧ k ≤ 1) (x : V) : ‖a + k • (x - a) - a‖ ≤ ‖x - a‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hk.2

variable {U : Set V} (ε : ℝ)

/-! ### The regular NDR datum -/

variable {ε}

variable (hε : 0 < ε) (hball : ball a (2 * ε) ⊆ U) (ha : a ∈ U)

/-! ### Homotopy extension by a radial cone formula -/

variable (ε) in
/-- The normalized radius `s = ‖x - a‖ / ε`. -/
noncomputable def sR (x : V) : ℝ := ‖x - a‖ / ε

variable (ε) in
/-- The cone coefficient `clamp (2 (s - t) / ((2 - t) s))`. -/
noncomputable def cCoef (x : V) (t : ℝ) : ℝ :=
  min 1 (max 0 (2 * (sR (a := a) ε x - t) / ((2 - t) * sR (a := a) ε x)))

lemma cCoef_mem (x : V) (t : ℝ) : 0 ≤ cCoef (a := a) ε x t ∧ cCoef (a := a) ε x t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

variable (ε) in
/-- The radial part of the cone retraction. -/
noncomputable def cR (x : V) (t : ℝ) : V := a + cCoef (a := a) ε x t • (x - a)

include hε in
lemma sR_pos {x : V} (hx : x ≠ a) : 0 < sR (a := a) ε x :=
  div_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)) hε

include hε in
lemma continuousAt_cR (p : V × ℝ) (hp : p.2 ≤ 1) :
    ContinuousAt (fun q : V × ℝ => cR (a := a) ε q.1 q.2) p := by
  refine continuousAt_radial (k := fun q : V × ℝ => cCoef (a := a) ε q.1 q.2)
    (fun q => cCoef_mem q.1 q.2) continuousAt_fst ?_
  by_cases h : p.1 = a
  · exact Or.inl h
  · right
    have hne : (2 - p.2) * sR (a := a) ε p.1 ≠ 0 :=
      mul_ne_zero (by linarith) (sR_pos hε h).ne'
    unfold cCoef sR
    exact continuousAt_const.min (continuousAt_const.max (ContinuousAt.div₀ (by fun_prop) (by fun_prop) hne))

include hε in
lemma cCoef_of_le {x : V} {t : ℝ} (h : sR (a := a) ε x ≤ t) (ht : t ≤ 1) : cCoef (a := a) ε x t = 0 := by
  have hs : 0 ≤ sR (a := a) ε x := div_nonneg (norm_nonneg _) hε.le
  have : 2 * (sR (a := a) ε x - t) / ((2 - t) * sR (a := a) ε x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) hs)
  rw [cCoef, max_eq_left this, min_eq_right zero_le_one]

include hε in
lemma cCoef_eq_one {x : V} {t : ℝ} (hx : 2 * ε ≤ ‖x - a‖) (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    cCoef (a := a) ε x t = 1 := by
  have hs : 2 ≤ sR (a := a) ε x := by rw [sR, le_div_iff₀ hε]; exact hx
  have h1 : 1 ≤ 2 * (sR (a := a) ε x - t) / ((2 - t) * sR (a := a) ε x) := by
    rw [one_le_div (mul_pos (by linarith) (by linarith))]; nlinarith
  rw [cCoef, max_eq_right (zero_le_one.trans h1), min_eq_left h1]

include hε in
lemma cCoef_zero {x : V} (hx : x ≠ a) : cCoef (a := a) ε x 0 = 1 := by
  have hs := sR_pos hε hx
  rw [cCoef, sub_zero, sub_zero, div_self (by positivity), max_eq_right zero_le_one, min_self]

include hε hball in
lemma cR_mem {x : V} (hx : x ∈ U) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) : cR (a := a) ε x t ∈ U := by
  by_cases hr : ‖x - a‖ < 2 * ε
  · apply hball
    rw [mem_ball, dist_eq_norm]
    exact (norm_radial_sub_le _ (cCoef_mem x t) x).trans_lt hr
  · rw [cR, cCoef_eq_one hε (not_lt.1 hr) ht0 ht, one_smul, add_sub_cancel]
    exact hx

variable {Y : Type*} [TopologicalSpace Y] (f : C(U, Y)) (H : C(I, Y))

/-- The homotopy extension: `f` along the cone retraction where `t ≤ s`, and `H(t - s)` where
`s ≤ t`. -/
noncomputable def extend : U × I → Y := fun q =>
  if (q.2 : ℝ) ≤ sR (a := a) ε q.1 then f ⟨cR (a := a) ε q.1 q.2, cR_mem hε hball q.1.2 q.2.2.1 q.2.2.2⟩
  else H (projIcc 0 1 zero_le_one ((q.2 : ℝ) - sR (a := a) ε q.1))

include ha in
lemma continuous_extend (h0 : H 0 = f ⟨a, ha⟩) : Continuous (extend hε hball f H) := by
  refine Continuous.if_le ?_ ?_ (by fun_prop) ?_ ?_
  · refine f.continuous.comp (Continuous.subtype_mk ?_ _)
    have e : (fun q : U × I => cR (a := a) ε (q.1 : V) (q.2 : ℝ)) =
        (fun q : V × ℝ => cR (a := a) ε q.1 q.2) ∘ (fun q : U × I => ((q.1 : V), (q.2 : ℝ))) := rfl
    rw [e]
    exact continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (continuousAt_cR hε _ q.2.2.2) (by fun_prop)
  · refine H.continuous.comp (continuous_projIcc.comp ?_)
    unfold sR; fun_prop (disch := exact hε.ne')
  · unfold sR; fun_prop (disch := exact hε.ne')
  · intro q hq
    have hc : cR (a := a) ε q.1 q.2 = a := by
      rw [cR, cCoef_of_le hε hq.ge q.2.2.2, zero_smul, add_zero]
    have hp : projIcc (0 : ℝ) 1 zero_le_one ((q.2 : ℝ) - sR (a := a) ε q.1) = 0 := by
      rw [hq, sub_self, projIcc_left]; rfl
    rw [hp, h0]
    exact congrArg f (Subtype.ext hc)

/-- For `U` open in a real normed space and `a ∈ U`,
the point inclusion `{a} ↪ U` is closed and has the homotopy extension property for maps into an
arbitrary topological space. -/
theorem point_closed_hep {U : Set V} (hU : IsOpen U) (ha : a ∈ U) :
    IsClosed ({⟨a, ha⟩} : Set U) ∧
    ∀ {Y : Type*} [TopologicalSpace Y] (f : C(U, Y)) (H : C(I, Y)), H 0 = f ⟨a, ha⟩ →
      ∃ G : C(U × I, Y), (∀ x, G (x, 0) = f x) ∧ ∀ t, G (⟨a, ha⟩, t) = H t := by
  refine ⟨isClosed_singleton, fun {Y} _ f H h0 => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU a ha
  have hε : 0 < δ / 2 := half_pos hδ
  have hball' : ball a (2 * (δ / 2)) ⊆ U := by rwa [mul_div_cancel₀ _ two_ne_zero]
  refine ⟨⟨extend hε hball' f H, continuous_extend hε hball' ha f H h0⟩, fun x => ?_, fun t => ?_⟩
  · show extend hε hball' f H (x, 0) = f x
    rw [extend]
    split_ifs with h
    swap
    · exact absurd (div_nonneg (norm_nonneg _) hε.le) h
    congr 1
    apply Subtype.ext
    show cR (a := a) (δ / 2) x 0 = x
    by_cases hx : (x : V) = a
    · rw [cR, hx, sub_self, smul_zero, add_zero]
    · rw [cR, cCoef_zero hε hx, one_smul, add_sub_cancel]
  · show extend hε hball' f H (⟨a, ha⟩, t) = H t
    have hs : sR (a := a) (δ / 2) a = 0 := by simp [sR]
    rw [extend, hs]
    split_ifs with h
    · have ht : t = 0 := Subtype.ext (le_antisymm h t.2.1)
      subst ht
      rw [h0]
      congr 1
      apply Subtype.ext
      simp [cR]
    · rw [sub_zero, projIcc_val]

end PointNDR

end StableAdams.AlgebraicPermutativeCategories
