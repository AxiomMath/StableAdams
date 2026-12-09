module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Covering.PuncturedPlane.CoveringCohomology
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Covering spaces of punctured discs

Application: dévissage
of curves at their finitely many bad points, where punctured neighbourhoods are coverings of punctured discs.

* `contractible_of_embed`: a space embedded in `ℂ` with star-convex (nonempty) image is contractible;
* **`constCoh_cover_pdisc`**: every covering space of a punctured disc `B(c₀, ρ) ∖ {c₀}` has vanishing `ConstCoh` in
  degrees `≥ 2` (slit the disc along the vertical diameter: two star-shaped pieces meeting in two convex
  half-discs; Mayer–Vietoris for coverings).
-/

noncomputable section

open Set Topology Complex CategoryTheory StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

lemma contractible_of_embed {Y : Type} [TopologicalSpace Y] (φ : Y → ℂ) (hφ : IsEmbedding φ) (x : ℂ)
    (h : StarConvex ℝ x (Set.range φ)) [Nonempty Y] : ContractibleSpace Y := by
  have := h.contractibleSpace (Set.range_nonempty φ)
  exact hφ.toHomeomorph.contractibleSpace

/-- The punctured disc. -/
abbrev PDisc (c₀ : ℂ) (ρ : ℝ) : Set ℂ := Metric.ball c₀ ρ \ {c₀}

lemma re_add_smul (z w : ℂ) (s t : ℝ) : (s • z + t • w).re = s * z.re + t * w.re := by
  simp [Complex.add_re, Complex.real_smul]

lemma im_add_smul (z w : ℂ) (s t : ℝ) : (s • z + t • w).im = s * z.im + t * w.im := by
  simp [Complex.add_im, Complex.real_smul]

variable (k : Type) [Field k] (c₀ : ℂ) {ρ : ℝ}

/-- The slit punctured disc (downward slit), as a set of `ℂ`. -/
def pdDown : Set ℂ := {z | z ∈ PDisc c₀ ρ ∧ ¬ (z.re = c₀.re ∧ z.im ≤ c₀.im)}

/-- The slit punctured disc (upward slit). -/
def pdUp : Set ℂ := {z | z ∈ PDisc c₀ ρ ∧ ¬ (z.re = c₀.re ∧ c₀.im ≤ z.im)}

lemma starConvex_pdDown (hρ : 0 < ρ) :
    StarConvex ℝ (c₀ + ((ρ / 2 : ℝ) : ℂ) * I) (pdDown c₀ (ρ := ρ)) := by
  intro w hw s t hs ht hst
  set c := c₀ + ((ρ / 2 : ℝ) : ℂ) * I
  have hcre : c.re = c₀.re := by simp [c]
  have hcim : c.im = c₀.im + ρ / 2 := by simp [c]
  have hcb : c ∈ Metric.ball c₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]; linarith
  have hball : s • c + t • w ∈ Metric.ball c₀ ρ :=
    (convex_ball c₀ ρ) hcb hw.1.1 hs ht hst
  have key : ¬ ((s • c + t • w).re = c₀.re ∧ (s • c + t • w).im ≤ c₀.im) := by
    rintro ⟨h1, h2⟩
    rw [re_add_smul, hcre] at h1
    rw [im_add_smul, hcim] at h2
    rcases eq_or_lt_of_le ht with h0 | h0
    · subst h0; simp at hst; subst hst; linarith
    · have hwre : w.re = c₀.re := by
        have : t * w.re = t * c₀.re := by linarith [show s * c₀.re + t * c₀.re = c₀.re by rw [← add_mul, hst, one_mul]]
        exact mul_left_cancel₀ h0.ne' this
      have hwim : c₀.im < w.im := by
        by_contra hle; push Not at hle; exact hw.2 ⟨hwre, hle⟩
      have e1 := mul_pos h0 (sub_pos.2 hwim)
      have e2 : 0 ≤ s * (ρ / 2) := mul_nonneg hs (by linarith)
      have e3 : s * c₀.im + t * c₀.im = c₀.im := by rw [← add_mul, hst, one_mul]
      have k2 : s * (c₀.im + ρ / 2) + t * w.im = c₀.im + (s * (ρ / 2) + t * (w.im - c₀.im)) := by
        linear_combination e3
      linarith
  refine ⟨⟨hball, fun h => key ⟨?_, ?_⟩⟩, key⟩
  · rw [Set.mem_singleton_iff] at h; rw [h]
  · rw [Set.mem_singleton_iff] at h; rw [h]

lemma starConvex_pdUp (hρ : 0 < ρ) :
    StarConvex ℝ (c₀ - ((ρ / 2 : ℝ) : ℂ) * I) (pdUp c₀ (ρ := ρ)) := by
  intro w hw s t hs ht hst
  set c := c₀ - ((ρ / 2 : ℝ) : ℂ) * I
  have hcre : c.re = c₀.re := by simp [c]
  have hcim : c.im = c₀.im - ρ / 2 := by simp [c]
  have hcb : c ∈ Metric.ball c₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [c, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]; linarith
  have hball : s • c + t • w ∈ Metric.ball c₀ ρ :=
    (convex_ball c₀ ρ) hcb hw.1.1 hs ht hst
  have key : ¬ ((s • c + t • w).re = c₀.re ∧ c₀.im ≤ (s • c + t • w).im) := by
    rintro ⟨h1, h2⟩
    rw [re_add_smul, hcre] at h1
    rw [im_add_smul, hcim] at h2
    rcases eq_or_lt_of_le ht with h0 | h0
    · subst h0; simp at hst; subst hst; linarith
    · have hwre : w.re = c₀.re := by
        have : t * w.re = t * c₀.re := by linarith [show s * c₀.re + t * c₀.re = c₀.re by rw [← add_mul, hst, one_mul]]
        exact mul_left_cancel₀ h0.ne' this
      have hwim : w.im < c₀.im := by
        by_contra hle; push Not at hle; exact hw.2 ⟨hwre, hle⟩
      have e1 := mul_pos h0 (sub_pos.2 hwim)
      have e2 : 0 ≤ s * (ρ / 2) := mul_nonneg hs (by linarith)
      have e3 : s * c₀.im + t * c₀.im = c₀.im := by rw [← add_mul, hst, one_mul]
      have k2 : s * (c₀.im - ρ / 2) + t * w.im = c₀.im - (s * (ρ / 2) + t * (c₀.im - w.im)) := by
        linear_combination e3
      linarith
  refine ⟨⟨hball, fun h => key ⟨?_, ?_⟩⟩, key⟩
  · rw [Set.mem_singleton_iff] at h; rw [h]
  · rw [Set.mem_singleton_iff] at h; rw [h]

lemma convex_ball_re_gt (r : ℝ) : Convex ℝ (Metric.ball c₀ ρ ∩ {z : ℂ | r < z.re}) :=
  (convex_ball _ _).inter fun x hx y hy s t hs ht hst => by
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [re_add_smul]
    have e3 : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0; simp at hst; subst hst; linarith
    · nlinarith [mul_lt_mul_of_pos_left hx h0, mul_le_mul_of_nonneg_left hy.le ht]

lemma convex_ball_re_lt (r : ℝ) : Convex ℝ (Metric.ball c₀ ρ ∩ {z : ℂ | z.re < r}) :=
  (convex_ball _ _).inter fun x hx y hy s t hs ht hst => by
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [re_add_smul]
    have e3 : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0; simp at hst; subst hst; linarith
    · nlinarith [mul_lt_mul_of_pos_left hx h0, mul_le_mul_of_nonneg_left hy.le ht]

/-- **Every covering space of a punctured disc has no cohomology in degrees `≥ 2`.** -/
theorem constCoh_cover_pdisc (hρ : 0 < ρ) (E : TopCat.{0}) (f : E → TopCat.of (PDisc c₀ ρ))
    (hf : IsCoveringMap f) (m : ℕ) : ∀ c : ConstCoh.H k (TopCat.toSSet.obj E) (m + 2), c = 0 := by
  let T := TopCat.of (PDisc c₀ ρ)
  have hcre : Continuous fun y : T => y.1.re := Complex.continuous_re.comp continuous_subtype_val
  have hcim : Continuous fun y : T => y.1.im := Complex.continuous_im.comp continuous_subtype_val
  let U : Set T := {y | ¬ (y.1.re = c₀.re ∧ y.1.im ≤ c₀.im)}
  let U' : Set T := {y | ¬ (y.1.re = c₀.re ∧ c₀.im ≤ y.1.im)}
  have hU : IsOpen U :=
    ((isClosed_eq hcre continuous_const).inter (isClosed_le hcim continuous_const)).isOpen_compl
  have hU' : IsOpen U' :=
    ((isClosed_eq hcre continuous_const).inter (isClosed_le continuous_const hcim)).isOpen_compl
  have hUU : U ∪ U' = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_contra hy
    simp only [mem_union, U, U', mem_ofPred_eq, not_or, not_not] at hy
    exact y.2.2 (Complex.ext hy.1.1 (le_antisymm hy.1.2 hy.2.2))
  have hmid : c₀ + ((ρ / 2 : ℝ) : ℂ) * I ∈ PDisc c₀ ρ ∧ c₀ - ((ρ / 2 : ℝ) : ℂ) * I ∈ PDisc c₀ ρ ∧
      c₀ + ((ρ / 2 : ℝ) : ℂ) ∈ PDisc c₀ ρ ∧ c₀ - ((ρ / 2 : ℝ) : ℂ) ∈ PDisc c₀ ρ := by
    have hn : ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have hne : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one]; exact hn
    · intro h; rw [Set.mem_singleton_iff, add_eq_left] at h
      exact (mul_ne_zero hne Complex.I_ne_zero) h
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one]; exact hn
    · intro h; rw [Set.mem_singleton_iff, sub_eq_self] at h
      exact (mul_ne_zero hne Complex.I_ne_zero) h
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hn
    · intro h; rw [Set.mem_singleton_iff, add_eq_left] at h; exact hne h
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hn
    · intro h; rw [Set.mem_singleton_iff, sub_eq_self] at h; exact hne h
  refine constCoh_cover_pair_eq_zero k U U' hU hU' hUU ?_ ?_ ?_ E f hf m
  · have : Nonempty (TopCat.of U) := ⟨⟨⟨_, hmid.1⟩, fun h => by
      have := h.2; simp at this; linarith⟩⟩
    have hφ : IsEmbedding fun y : TopCat.of U => (y.1.1 : ℂ) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hr : Set.range (fun y : TopCat.of U => (y.1.1 : ℂ)) = pdDown c₀ (ρ := ρ) := by
      ext z; exact ⟨fun ⟨y, hy⟩ => hy ▸ ⟨y.1.2, y.2⟩, fun hz => ⟨⟨⟨z, hz.1⟩, hz.2⟩, rfl⟩⟩
    have := contractible_of_embed _ hφ _ (hr ▸ starConvex_pdDown c₀ hρ)
    exact covAcyc_of_contractible k (TopCat.of U)
  · have : Nonempty (TopCat.of U') := ⟨⟨⟨_, hmid.2.1⟩, fun h => by
      have := h.2; simp at this; linarith⟩⟩
    have hφ : IsEmbedding fun y : TopCat.of U' => (y.1.1 : ℂ) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hr : Set.range (fun y : TopCat.of U' => (y.1.1 : ℂ)) = pdUp c₀ (ρ := ρ) := by
      ext z; exact ⟨fun ⟨y, hy⟩ => hy ▸ ⟨y.1.2, y.2⟩, fun hz => ⟨⟨⟨z, hz.1⟩, hz.2⟩, rfl⟩⟩
    have := contractible_of_embed _ hφ _ (hr ▸ starConvex_pdUp c₀ hρ)
    exact covAcyc_of_contractible k (TopCat.of U')
  · let W := (U ∩ U' : Set T)
    have hmem : ∀ t : W, t.1.1.re ≠ c₀.re := fun t h => by
      rcases le_total t.1.1.im c₀.im with hle | hle
      · exact t.2.1 ⟨h, hle⟩
      · exact t.2.2 ⟨h, hle⟩
    let κ0 : W → Bool := fun t => decide (c₀.re < t.1.1.re)
    have hκ : Continuous κ0 := by
      refine continuous_discrete_rng.2 fun b => ?_
      have hc : Continuous fun t : W => t.1.1.re := hcre.comp continuous_subtype_val
      cases b
      · have : κ0 ⁻¹' {false} = {t | t.1.1.re < c₀.re} := by
          ext t
          simp only [κ0, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt, mem_ofPred_eq]
          exact ⟨fun h => lt_of_le_of_ne h (hmem t), le_of_lt⟩
        rw [this]; exact isOpen_lt hc continuous_const
      · have : κ0 ⁻¹' {true} = {t | c₀.re < t.1.1.re} := by ext t; simp [κ0]
        rw [this]; exact isOpen_lt continuous_const hc
    let κ : C(W, Bool) := ⟨κ0, hκ⟩
    refine covAcyc_of_fibres k κ fun d => ?_
    have hφ : IsEmbedding fun y : κ ⁻¹' {d} => (y.1.1.1 : ℂ) :=
      IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    have hvert : ∀ z : ℂ, z.re ≠ c₀.re → z ∈ Metric.ball c₀ ρ → z ∈ PDisc c₀ ρ ∧
        (¬ (z.re = c₀.re ∧ z.im ≤ c₀.im)) ∧ ¬ (z.re = c₀.re ∧ c₀.im ≤ z.im) := fun z hz hb =>
      ⟨⟨hb, fun h => hz (by rw [Set.mem_singleton_iff] at h; rw [h])⟩, fun h => hz h.1, fun h => hz h.1⟩
    cases d
    · have hr : Set.range (fun y : κ ⁻¹' {false} => (y.1.1.1 : ℂ)) =
          Metric.ball c₀ ρ ∩ {z : ℂ | z.re < c₀.re} := by
        ext z
        constructor
        · rintro ⟨y, rfl⟩
          have hy : κ0 y.1 = false := y.2
          simp only [κ0, decide_eq_false_iff_not, not_lt] at hy
          exact ⟨y.1.1.2.1, lt_of_le_of_ne hy (hmem y.1)⟩
        · rintro ⟨hb, hz⟩
          obtain ⟨h1, h2, h3⟩ := hvert z hz.ne hb
          exact ⟨⟨⟨⟨z, h1⟩, h2, h3⟩, by
            show decide (c₀.re < z.re) = false
            simp only [decide_eq_false_iff_not, not_lt]; exact le_of_lt hz⟩, rfl⟩
      have : Nonempty (κ ⁻¹' {false}) := by
        obtain ⟨h1, h2, h3⟩ := hvert _ (by simp; linarith) hmid.2.2.2.1
        exact ⟨⟨⟨⟨_, h1⟩, h2, h3⟩, by
          show decide (c₀.re < (c₀ - ((ρ / 2 : ℝ) : ℂ)).re) = false
          simp only [decide_eq_false_iff_not, not_lt]; simp; linarith⟩⟩
      have := contractible_of_embed _ hφ (c₀ - ((ρ / 2 : ℝ) : ℂ))
        (hr ▸ (convex_ball_re_lt c₀ c₀.re).starConvex ⟨hmid.2.2.2.1, by show (c₀ - ((ρ / 2 : ℝ) : ℂ)).re < c₀.re; simp; linarith⟩)
      exact covAcyc_of_contractible k _
    · have hr : Set.range (fun y : κ ⁻¹' {true} => (y.1.1.1 : ℂ)) =
          Metric.ball c₀ ρ ∩ {z : ℂ | c₀.re < z.re} := by
        ext z
        constructor
        · rintro ⟨y, rfl⟩
          have hy : κ0 y.1 = true := y.2
          simp only [κ0, decide_eq_true_eq] at hy
          exact ⟨y.1.1.2.1, hy⟩
        · rintro ⟨hb, hz⟩
          obtain ⟨h1, h2, h3⟩ := hvert z hz.ne' hb
          exact ⟨⟨⟨⟨z, h1⟩, h2, h3⟩, by
            show decide (c₀.re < z.re) = true
            simpa using hz⟩, rfl⟩
      have : Nonempty (κ ⁻¹' {true}) := by
        obtain ⟨h1, h2, h3⟩ := hvert _ (by simp; linarith) hmid.2.2.1.1
        exact ⟨⟨⟨⟨_, h1⟩, h2, h3⟩, by simp [κ, κ0]; linarith⟩⟩
      have := contractible_of_embed _ hφ (c₀ + ((ρ / 2 : ℝ) : ℂ))
        (hr ▸ (convex_ball_re_gt c₀ c₀.re).starConvex ⟨hmid.2.2.1.1, by simp; linarith⟩)
      exact covAcyc_of_contractible k _

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
