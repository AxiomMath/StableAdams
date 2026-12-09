module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Chain-supported couplings on a grid of vertices

A probability measure on `Fin (p+1) × Fin (q+1)` (product order) whose support is a chain is
uniquely determined by its two marginals, and every pair of marginals is realized by such a
measure. Every chain-supported measure is the pushforward of the masses of its support along the
increasing enumeration of the support, and every pushforward along a monotone map factors through
this canonical simplex.
-/

open Finset

namespace StableAdams.GammaSpaceHomotopyTheory.ChainCoupling

noncomputable section

section General

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma map_apply [DecidableEq Y] (f : X → Y) (s : stdSimplex ℝ X) (y : Y) :
    stdSimplex.map f s y = ∑ x with f x = y, s x :=
  FunOnFinite.linearMap_apply_apply _ _ _ _ _

lemma map_apply_of_injective {f : X → Y} (hf : Function.Injective f) (s : stdSimplex ℝ X)
    (x : X) : stdSimplex.map f s (f x) = s x := by
  classical
  rw [map_apply]
  simp [hf.eq_iff, Finset.sum_filter]

lemma map_apply_eq_zero {f : X → Y} (s : stdSimplex ℝ X) {y : Y} (h : ∀ x, f x ≠ y) :
    stdSimplex.map f s y = 0 := by
  classical
  rw [map_apply]
  simp [h]

lemma map_injective {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (stdSimplex.map (S := ℝ) f) := by
  intro s t h
  ext x
  rw [← map_apply_of_injective hf s x, ← map_apply_of_injective hf t x, h]

lemma le_map_apply (f : X → Y) (s : stdSimplex ℝ X) (x : X) :
    s x ≤ stdSimplex.map f s (f x) := by
  classical
  rw [map_apply]
  exact Finset.single_le_sum (f := fun x => s x) (fun _ _ => stdSimplex.zero_le _ _)
    (by simp)

lemma sum_ite_map (f : X → Y) (s : stdSimplex ℝ X) (r : Y → Prop) [DecidablePred r] :
    ∑ y, (if r y then stdSimplex.map f s y else 0) = ∑ x, if r (f x) then s x else 0 := by
  classical
  simp_rw [map_apply, Finset.sum_filter]
  calc ∑ y, (if r y then ∑ x, (if f x = y then s x else 0) else 0)
      = ∑ y, ∑ x, (if f x = y then (if r y then s x else 0) else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : r y <;> simp [h]
    _ = ∑ x, ∑ y, (if f x = y then (if r y then s x else 0) else 0) := Finset.sum_comm
    _ = _ := by simp

/-- A measure on a preordered finite type is chain-supported if any two points of positive mass
are comparable. -/
def IsChainSupported [Preorder X] (μ : stdSimplex ℝ X) : Prop :=
  ∀ a b, 0 < μ a → 0 < μ b → a ≤ b ∨ b ≤ a

lemma isChainSupported_map [Preorder X] {n : ℕ} (σ : Fin (n + 1) →o X)
    (w : stdSimplex ℝ (Fin (n + 1))) : IsChainSupported (stdSimplex.map σ w) := by
  have key : ∀ a, 0 < stdSimplex.map σ w a → ∃ i, σ i = a := by
    intro a ha
    by_contra h
    push Not at h
    rw [map_apply_eq_zero w h] at ha
    exact lt_irrefl _ ha
  intro a b ha hb
  obtain ⟨i, rfl⟩ := key a ha
  obtain ⟨j, rfl⟩ := key b hb
  rcases le_total i j with h | h
  · exact Or.inl (σ.monotone h)
  · exact Or.inr (σ.monotone h)

/-! ### Enumerating the support of a measure on a linear order -/

section Linear

variable [LinearOrder X]

/-- The support of a measure. -/
def gSupp (μ : stdSimplex ℝ X) : Finset X := Finset.univ.filter fun z => 0 < μ z

omit [LinearOrder X] in
lemma gSupp_nonempty (μ : stdSimplex ℝ X) : (gSupp μ).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ z, μ z = 0 := fun z => by
    have : z ∉ gSupp μ := by simp [h]
    simp only [gSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
    exact le_antisymm this (stdSimplex.zero_le _ _)
  have := stdSimplex.sum_eq_one μ
  simp [h0] at this

/-- One less than the number of points of positive mass. -/
def gDim (μ : stdSimplex ℝ X) : ℕ := (gSupp μ).card - 1

omit [LinearOrder X] in
lemma card_gSupp (μ : stdSimplex ℝ X) : (gSupp μ).card = gDim μ + 1 :=
  (Nat.sub_add_cancel (gSupp_nonempty μ).card_pos).symm

/-- The increasing enumeration of the support. -/
def gEnum (μ : stdSimplex ℝ X) : Fin (gDim μ + 1) ↪o X :=
  (gSupp μ).orderEmbOfFin (card_gSupp μ)

lemma gEnum_pos (μ : stdSimplex ℝ X) (i : Fin (gDim μ + 1)) : 0 < μ (gEnum μ i) := by
  exact (Finset.mem_filter.1 ((gSupp μ).orderEmbOfFin_mem (card_gSupp μ) i)).2

lemma exists_gEnum_eq (μ : stdSimplex ℝ X) {z : X} (hz : 0 < μ z) : ∃ i, gEnum μ i = z := by
  have hmem : z ∈ (gSupp μ : Set X) := by simp [gSupp, hz]
  rw [← (gSupp μ).range_orderEmbOfFin (card_gSupp μ)] at hmem
  exact hmem

/-- The masses of the support points, in increasing order. -/
def gWeights (μ : stdSimplex ℝ X) : stdSimplex ℝ (Fin (gDim μ + 1)) :=
  ⟨fun i => μ (gEnum μ i), fun i => stdSimplex.zero_le _ _, by
    classical
    have himg : Finset.univ.image (gEnum μ) = gSupp μ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        simpa [gSupp] using gEnum_pos μ i
      · intro hz
        exact exists_gEnum_eq μ (by simpa [gSupp] using hz)
    have h1 : ∑ i, μ (gEnum μ i) = ∑ z ∈ gSupp μ, μ z := by
      rw [← himg, Finset.sum_image (fun i _ j _ h => (gEnum μ).injective h)]
    rw [h1, gSupp, Finset.sum_filter_of_ne (fun z _ hz =>
      lt_of_le_of_ne (stdSimplex.zero_le _ _) (Ne.symm hz))]
    exact stdSimplex.sum_eq_one μ⟩

lemma gWeights_apply (μ : stdSimplex ℝ X) (i : Fin (gDim μ + 1)) :
    gWeights μ i = μ (gEnum μ i) := rfl

lemma map_gEnum_gWeights (μ : stdSimplex ℝ X) : stdSimplex.map (gEnum μ) (gWeights μ) = μ := by
  ext z
  by_cases hz : 0 < μ z
  · obtain ⟨i, rfl⟩ := exists_gEnum_eq μ hz
    rw [map_apply_of_injective (gEnum μ).injective]
    rfl
  · rw [map_apply_eq_zero]
    · exact (le_antisymm (not_lt.1 hz) (stdSimplex.zero_le _ _)).symm
    · rintro i rfl
      exact hz (gEnum_pos μ i)

end Linear

end General

/-! ### The grid -/

/-- The vertex poset of `Δ[p] × Δ[q]`. -/
abbrev P (p q : ℕ) := Fin (p + 1) × Fin (q + 1)

/-- Cumulative distribution function, indexed by `ℕ`: `cdf s k = ∑_{i < k} s i`. -/
def cdf {n : ℕ} (s : Fin (n + 1) → ℝ) (k : ℕ) : ℝ := ∑ i : Fin (n + 1), if (i : ℕ) < k then s i else 0

section Cdf

variable {n : ℕ}

lemma cdf_zero (s : Fin (n + 1) → ℝ) : cdf s 0 = 0 := by simp [cdf]

lemma cdf_top (s : Fin (n + 1) → ℝ) : cdf s (n + 1) = ∑ i, s i := by
  simp only [cdf, Fin.is_lt, ite_true]

lemma cdf_succ (s : Fin (n + 1) → ℝ) (a : Fin (n + 1)) :
    cdf s (a + 1) = cdf s a + s a := by
  unfold cdf
  rw [← Fintype.sum_ite_eq' a s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (i : ℕ) a with h | h | h
  · have : i ≠ a := fun e => by simp [e] at h
    simp [h, this, Nat.lt_succ_of_lt h]
  · have : i = a := Fin.ext h
    subst this
    simp
  · have : i ≠ a := fun e => by simp [e] at h
    have h' : ¬ (i : ℕ) < a + 1 := by omega
    simp [this, h', not_lt.2 h.le]

lemma cdf_mono (s : stdSimplex ℝ (Fin (n + 1))) {k k' : ℕ} (h : k ≤ k') :
    cdf s k ≤ cdf s k' := by
  unfold cdf
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact stdSimplex.zero_le _ _
  · exact le_rfl

lemma cdf_nonneg (s : stdSimplex ℝ (Fin (n + 1))) (k : ℕ) : 0 ≤ cdf s k := by
  simpa [cdf_zero] using cdf_mono s (Nat.zero_le k)

lemma cdf_le_one (s : stdSimplex ℝ (Fin (n + 1))) (k : ℕ) : cdf s k ≤ 1 := by
  rw [← stdSimplex.sum_eq_one s]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact stdSimplex.zero_le _ _

lemma cdf_top' (s : stdSimplex ℝ (Fin (n + 1))) : cdf s (n + 1) = 1 := by
  rw [cdf_top]; exact stdSimplex.sum_eq_one s

end Cdf

variable {p q : ℕ}

/-! ### Uniqueness -/

/-- The two-dimensional cumulative distribution function. -/
def cdf2 (μ : P p q → ℝ) (k l : ℕ) : ℝ :=
  ∑ z, if (z.1 : ℕ) < k ∧ (z.2 : ℕ) < l then μ z else 0

lemma inclusion_exclusion (μ : P p q → ℝ) (a : Fin (p + 1)) (b : Fin (q + 1)) :
    μ (a, b) = cdf2 μ (a + 1) (b + 1) - cdf2 μ a (b + 1) - cdf2 μ (a + 1) b + cdf2 μ a b := by
  unfold cdf2
  rw [← Fintype.sum_ite_eq' (a, b) μ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨x, y⟩ := z
  have hxy : ((x, y) = (a, b)) ↔ ((x : ℕ) = a ∧ (y : ℕ) = b) := by
    simp [Prod.ext_iff, Fin.ext_iff]
  simp only [hxy]
  split_ifs <;> first | ring1 | omega

lemma sum_ite_and_eq {X : Type*} [Fintype X] (μ : X → ℝ) (h0 : ∀ z, 0 ≤ μ z)
    (A B : X → Prop) [DecidablePred A] [DecidablePred B] (h : ∀ z, 0 < μ z → A z → B z) :
    (∑ z, if A z ∧ B z then μ z else 0) = ∑ z, (if A z then μ z else 0) ∧
      (∑ z, if A z then μ z else 0) ≤ ∑ z, if B z then μ z else 0 := by
  have hz : ∀ z, μ z = 0 ∨ 0 < μ z := fun z => (h0 z).eq_or_lt.imp Eq.symm id
  constructor
  · refine Finset.sum_congr rfl fun z _ => ?_
    rcases hz z with hz | hz
    · simp [hz]
    · by_cases hA : A z
      · simp [hA, h z hz hA]
      · simp [hA]
  · refine Finset.sum_le_sum fun z _ => ?_
    rcases hz z with hz | hz
    · simp [hz]
    · by_cases hA : A z
      · simp [hA, h z hz hA]
      · simp only [hA, ite_false]
        split_ifs
        · exact h0 z
        · exact le_rfl

lemma cdf2_eq_min {μ : stdSimplex ℝ (P p q)} (hμ : IsChainSupported μ) (k l : ℕ) :
    cdf2 μ k l = min (∑ z, if (z.1 : ℕ) < k then μ z else 0)
      (∑ z, if (z.2 : ℕ) < l then μ z else 0) := by
  unfold cdf2
  have h0 : ∀ z, 0 ≤ μ z := stdSimplex.zero_le μ
  by_cases h : ∀ z, 0 < μ z → (z.1 : ℕ) < k → (z.2 : ℕ) < l
  · obtain ⟨h1, h2⟩ := sum_ite_and_eq μ h0 _ _ h
    rw [h1, min_eq_left h2]
  · push Not at h
    obtain ⟨z₀, hz₀, hk, hl⟩ := h
    have h' : ∀ z, 0 < μ z → (z.2 : ℕ) < l → (z.1 : ℕ) < k := by
      intro z hz hzl
      rcases hμ z z₀ hz hz₀ with hle | hle
      · exact lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hle.1) hk
      · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hle.2) hzl) (not_lt.2 hl)
    obtain ⟨h1, h2⟩ := sum_ite_and_eq μ h0 _ _ h'
    have e : ∀ z : P p q, ((z.1 : ℕ) < k ∧ (z.2 : ℕ) < l) ↔ ((z.2 : ℕ) < l ∧ (z.1 : ℕ) < k) :=
      fun _ => and_comm
    simp_rw [e]
    rw [h1, min_eq_right h2]

lemma marginal_fst_cdf (μ : stdSimplex ℝ (P p q)) (k : ℕ) :
    cdf (stdSimplex.map Prod.fst μ) k = ∑ z, if (z.1 : ℕ) < k then μ z else 0 :=
  sum_ite_map Prod.fst μ (fun i => (i : ℕ) < k)

lemma marginal_snd_cdf (μ : stdSimplex ℝ (P p q)) (k : ℕ) :
    cdf (stdSimplex.map Prod.snd μ) k = ∑ z, if (z.2 : ℕ) < k then μ z else 0 :=
  sum_ite_map Prod.snd μ (fun i => (i : ℕ) < k)

/-- A chain-supported measure on the grid is determined by its marginals. -/
theorem eq_of_marginals {μ ν : stdSimplex ℝ (P p q)} (hμ : IsChainSupported μ)
    (hν : IsChainSupported ν) (h₁ : stdSimplex.map Prod.fst μ = stdSimplex.map Prod.fst ν)
    (h₂ : stdSimplex.map Prod.snd μ = stdSimplex.map Prod.snd ν) : μ = ν := by
  have hG : ∀ k l, cdf2 μ k l = cdf2 ν k l := by
    intro k l
    rw [cdf2_eq_min hμ, cdf2_eq_min hν, ← marginal_fst_cdf, ← marginal_fst_cdf,
      ← marginal_snd_cdf, ← marginal_snd_cdf, h₁, h₂]
  ext ⟨a, b⟩
  rw [inclusion_exclusion (⇑μ), inclusion_exclusion (⇑ν), hG, hG, hG, hG]

/-! ### Existence -/

/-- The chain-supported coupling of two measures (the "north-west corner rule"). -/
def coupling (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1))) :
    P p q → ℝ := fun z =>
  min (cdf s (z.1 + 1)) (cdf t (z.2 + 1)) - min (cdf s z.1) (cdf t (z.2 + 1))
    - min (cdf s (z.1 + 1)) (cdf t z.2) + min (cdf s z.1) (cdf t z.2)

lemma min_supermodular {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    0 ≤ min x' y' - min x y' - min x' y + min x y := by
  simp only [min_def]
  split_ifs <;> linarith

lemma coupling_nonneg (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    (z : P p q) : 0 ≤ coupling s t z :=
  min_supermodular (cdf_mono s (Nat.le_succ _)) (cdf_mono t (Nat.le_succ _))

lemma telescope {m : ℕ} (G : ℕ → ℝ) (x y : ℝ) (hG0 : G 0 = 0) (hGtop : G (m + 1) = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    ∑ b : Fin (m + 1), (min y (G (b + 1)) - min x (G (b + 1)) - min y (G b) + min x (G b))
      = y - x := by
  have h := Fin.sum_univ_eq_sum_range
    (fun b => (min y (G (b + 1)) - min x (G (b + 1))) - (min y (G b) - min x (G b))) (m + 1)
  rw [Finset.sum_range_sub (fun b => min y (G b) - min x (G b))] at h
  rw [show (∑ b : Fin (m + 1), (min y (G (b + 1)) - min x (G (b + 1)) - min y (G b)
      + min x (G b))) = ∑ b : Fin (m + 1), ((min y (G (b + 1)) - min x (G (b + 1)))
      - (min y (G b) - min x (G b))) from Finset.sum_congr rfl fun _ _ => by ring, h, hG0, hGtop,
    min_eq_left hy1, min_eq_left hx1, min_eq_right hy, min_eq_right hx]
  ring

lemma coupling_sum_snd (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    (a : Fin (p + 1)) : ∑ b, coupling s t (a, b) = s a := by
  unfold coupling
  rw [telescope (cdf t) (cdf s a) (cdf s (a + 1)) (cdf_zero _) (cdf_top' t)
    (cdf_nonneg _ _) (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_le_one _ _), cdf_succ]
  ring

lemma coupling_sum_fst (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    (b : Fin (q + 1)) : ∑ a, coupling s t (a, b) = t b := by
  unfold coupling
  rw [show t b = cdf t (b + 1) - cdf t b by rw [cdf_succ]; ring,
    ← telescope (cdf s) (cdf t b) (cdf t (b + 1)) (cdf_zero _)
    (cdf_top' s) (cdf_nonneg _ _) (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_le_one _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [min_comm (cdf s _) (cdf t _), min_comm (cdf s _) (cdf t _), min_comm (cdf s _) (cdf t _),
    min_comm (cdf s _) (cdf t _)]
  ring

lemma coupling_pos_left (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    {a : Fin (p + 1)} {b : Fin (q + 1)} (h : 0 < coupling s t (a, b)) :
    cdf s a < cdf t (b + 1) := by
  by_contra hc
  push Not at hc
  have ha := cdf_mono s (Nat.le_succ (a : ℕ))
  have hb := cdf_mono t (Nat.le_succ (b : ℕ))
  unfold coupling at h
  simp only at h
  rw [min_eq_right (hc.trans ha), min_eq_right hc, min_eq_right (hb.trans (hc.trans ha)),
    min_eq_right (hb.trans hc)] at h
  linarith

lemma coupling_pos_right (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    {a : Fin (p + 1)} {b : Fin (q + 1)} (h : 0 < coupling s t (a, b)) :
    cdf t b < cdf s (a + 1) := by
  by_contra hc
  push Not at hc
  have ha := cdf_mono s (Nat.le_succ (a : ℕ))
  have hb := cdf_mono t (Nat.le_succ (b : ℕ))
  unfold coupling at h
  simp only at h
  rw [min_eq_left (hc.trans hb), min_eq_left (ha.trans (hc.trans hb)), min_eq_left hc,
    min_eq_left (ha.trans hc)] at h
  linarith

lemma coupling_not_cross (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    {a a' : Fin (p + 1)} {b b' : Fin (q + 1)} (ha : a < a') (hb : b' < b)
    (h : 0 < coupling s t (a, b)) (h' : 0 < coupling s t (a', b')) : False := by
  have e1 := coupling_pos_right s t h
  have e2 := coupling_pos_left s t h'
  have e3 := cdf_mono s (show (a : ℕ) + 1 ≤ a' from ha)
  have e4 := cdf_mono t (show (b' : ℕ) + 1 ≤ b from hb)
  linarith

lemma coupling_isChain (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    (z z' : P p q) (h : 0 < coupling s t z) (h' : 0 < coupling s t z') : z ≤ z' ∨ z' ≤ z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨a', b'⟩ := z'
  simp only [Prod.mk_le_mk]
  rcases lt_trichotomy a a' with ha | rfl | ha <;> rcases lt_trichotomy b b' with hb | rfl | hb
  · exact Or.inl ⟨ha.le, hb.le⟩
  · exact Or.inl ⟨ha.le, le_rfl⟩
  · exact (coupling_not_cross s t ha hb h h').elim
  · exact Or.inl ⟨le_rfl, hb.le⟩
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inr ⟨le_rfl, hb.le⟩
  · exact (coupling_not_cross s t ha hb h' h).elim
  · exact Or.inr ⟨ha.le, le_rfl⟩
  · exact Or.inr ⟨ha.le, hb.le⟩

/-- The chain-supported coupling as a point of the simplex on the grid. -/
def couplingSimplex (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1))) :
    stdSimplex ℝ (P p q) :=
  ⟨coupling s t, coupling_nonneg s t, by
    rw [Fintype.sum_prod_type]
    simp_rw [coupling_sum_snd]
    exact stdSimplex.sum_eq_one s⟩

lemma couplingSimplex_apply (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1)))
    (z : P p q) : couplingSimplex s t z = coupling s t z := rfl

theorem couplingSimplex_isChainSupported (s : stdSimplex ℝ (Fin (p + 1)))
    (t : stdSimplex ℝ (Fin (q + 1))) : IsChainSupported (couplingSimplex s t) :=
  coupling_isChain s t

theorem map_fst_couplingSimplex (s : stdSimplex ℝ (Fin (p + 1)))
    (t : stdSimplex ℝ (Fin (q + 1))) : stdSimplex.map Prod.fst (couplingSimplex s t) = s := by
  classical
  ext a
  rw [map_apply, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [couplingSimplex_apply]
  rw [Finset.sum_eq_single a]
  · simp [coupling_sum_snd]
  · intro a' _ ha'; simp [ha']
  · simp

theorem map_snd_couplingSimplex (s : stdSimplex ℝ (Fin (p + 1)))
    (t : stdSimplex ℝ (Fin (q + 1))) : stdSimplex.map Prod.snd (couplingSimplex s t) = t := by
  classical
  ext b
  rw [map_apply, Finset.sum_filter, Fintype.sum_prod_type_right]
  simp only [couplingSimplex_apply]
  rw [Finset.sum_eq_single b]
  · simp [coupling_sum_fst]
  · intro b' _ hb'; simp [hb']
  · simp

/-- Every pair of marginals is realized by a chain-supported measure on the grid. -/
theorem exists_chainSupported (s : stdSimplex ℝ (Fin (p + 1))) (t : stdSimplex ℝ (Fin (q + 1))) :
    ∃ μ : stdSimplex ℝ (P p q), IsChainSupported μ ∧ stdSimplex.map Prod.fst μ = s ∧
      stdSimplex.map Prod.snd μ = t :=
  ⟨couplingSimplex s t, couplingSimplex_isChainSupported s t, map_fst_couplingSimplex s t,
    map_snd_couplingSimplex s t⟩

/-! ### The canonical simplex of a measure on the grid -/

/-- The measure transported to the lexicographic order. -/
def toLexMeasure (μ : stdSimplex ℝ (P p q)) : stdSimplex ℝ (Lex (P p q)) :=
  stdSimplex.map toLex μ

lemma toLexMeasure_apply (μ : stdSimplex ℝ (P p q)) (z : P p q) :
    toLexMeasure μ (toLex z) = μ z :=
  map_apply_of_injective toLex.injective μ z

/-- One less than the number of points of positive mass. -/
def canonDim (μ : stdSimplex ℝ (P p q)) : ℕ := gDim (toLexMeasure μ)

/-- The support of `μ`, listed increasingly in the lexicographic order. -/
def canonEnum (μ : stdSimplex ℝ (P p q)) (i : Fin (canonDim μ + 1)) : P p q :=
  ofLex (gEnum (toLexMeasure μ) i)

/-- The masses of the support points of `μ`, in the order of `canonEnum`. -/
def canonWeights (μ : stdSimplex ℝ (P p q)) : stdSimplex ℝ (Fin (canonDim μ + 1)) :=
  gWeights (toLexMeasure μ)

lemma toLex_canonEnum (μ : stdSimplex ℝ (P p q)) (i : Fin (canonDim μ + 1)) :
    toLex (canonEnum μ i) = gEnum (toLexMeasure μ) i := rfl

lemma canonWeights_apply (μ : stdSimplex ℝ (P p q)) (i : Fin (canonDim μ + 1)) :
    canonWeights μ i = μ (canonEnum μ i) := by
  exact toLexMeasure_apply μ _

lemma canonEnum_pos (μ : stdSimplex ℝ (P p q)) (i : Fin (canonDim μ + 1)) :
    0 < μ (canonEnum μ i) := by
  rw [← canonWeights_apply]; exact gEnum_pos _ i

lemma exists_canonEnum_eq (μ : stdSimplex ℝ (P p q)) {z : P p q} (hz : 0 < μ z) :
    ∃ i, canonEnum μ i = z := by
  rw [← toLexMeasure_apply] at hz
  obtain ⟨i, hi⟩ := exists_gEnum_eq _ hz
  exact ⟨i, congrArg ofLex hi⟩

lemma canonEnum_injective (μ : stdSimplex ℝ (P p q)) : Function.Injective (canonEnum μ) :=
  ofLex.injective.comp (gEnum (toLexMeasure μ)).injective

lemma canonEnum_le_iff (μ : stdSimplex ℝ (P p q)) {i j : Fin (canonDim μ + 1)}
    (h : canonEnum μ i ≤ canonEnum μ j) : i ≤ j := by
  have := Prod.Lex.toLex_mono h
  exact (gEnum (toLexMeasure μ)).le_iff_le.1 this

lemma canonEnum_monotone {μ : stdSimplex ℝ (P p q)} (hμ : IsChainSupported μ) :
    Monotone (canonEnum μ) := by
  intro i j hij
  rcases hμ _ _ (canonEnum_pos μ i) (canonEnum_pos μ j) with h | h
  · exact h
  · have := le_antisymm hij (canonEnum_le_iff μ h)
    rw [this]

theorem map_canonEnum_canonWeights (μ : stdSimplex ℝ (P p q)) :
    stdSimplex.map (canonEnum μ) (canonWeights μ) = μ := by
  have h1 := stdSimplex.map_comp_apply (⇑(gEnum (toLexMeasure μ))) (⇑ofLex)
    (gWeights (toLexMeasure μ))
  rw [map_gEnum_gWeights, toLexMeasure, stdSimplex.map_comp_apply] at h1
  exact h1.symm.trans (stdSimplex.map_id_apply μ)

/-- Every pushforward along a monotone map to the grid factors through the canonical simplex of
the resulting measure. -/
theorem reduction {n : ℕ} (σ : Fin (n + 1) →o P p q) (w : stdSimplex ℝ (Fin (n + 1))) :
    ∃ (m : ℕ) (δ : Fin (m + 1) →o Fin (n + 1)) (w' : stdSimplex ℝ (Fin (m + 1)))
      (ρ : Fin (m + 1) →o Fin (canonDim (stdSimplex.map σ w) + 1)),
      stdSimplex.map δ w' = w ∧
      (∀ i, σ (δ i) = canonEnum (stdSimplex.map σ w) (ρ i)) ∧
      stdSimplex.map ρ w' = canonWeights (stdSimplex.map σ w) := by
  set μ := stdSimplex.map σ w with hμdef
  let δ := gEnum w
  have hpos : ∀ i, ∃ j, canonEnum μ j = σ (δ i) := fun i =>
    exists_canonEnum_eq μ (lt_of_lt_of_le (gEnum_pos w i) (le_map_apply σ w (δ i)))
  choose ρ hρ using hpos
  have hρmono : Monotone ρ := by
    intro i i' hii'
    apply canonEnum_le_iff μ
    rw [hρ, hρ]
    exact σ.monotone (δ.monotone hii')
  refine ⟨gDim w, δ.toOrderHom, gWeights w, ⟨ρ, hρmono⟩, map_gEnum_gWeights w,
    fun i => (hρ i).symm, ?_⟩
  apply map_injective (canonEnum_injective μ)
  change stdSimplex.map (canonEnum μ) (stdSimplex.map ρ (gWeights w)) = _
  rw [map_canonEnum_canonWeights, stdSimplex.map_comp_apply,
    show canonEnum μ ∘ ρ = σ ∘ δ from funext hρ, ← stdSimplex.map_comp_apply]
  change stdSimplex.map σ (stdSimplex.map (gEnum w) (gWeights w)) = μ
  rw [map_gEnum_gWeights]

/-- Every chain-supported measure on the grid is a pushforward along a monotone map from a
simplex. -/
theorem exists_monotone_rep (μ : stdSimplex ℝ (P p q)) (hμ : IsChainSupported μ) :
    ∃ (k : ℕ) (σ : Fin (k + 1) →o P p q) (w : stdSimplex ℝ (Fin (k + 1))),
      stdSimplex.map σ w = μ :=
  ⟨canonDim μ, ⟨canonEnum μ, canonEnum_monotone hμ⟩, canonWeights μ,
    map_canonEnum_canonWeights μ⟩

end

end StableAdams.GammaSpaceHomotopyTheory.ChainCoupling
