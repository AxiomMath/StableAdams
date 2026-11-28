module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.SimplicialComplex
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

/-!
# Barycentric subdivision

`L.sd` has the faces of `L` as vertices and the nonempty chains of faces as faces. The barycentre
map `beta` sends `u` to `∑ σ, u σ • bary σ`; its inverse `gamma` records the superlevel gaps
`|σ| · max 0 (min_σ t - max_{σᶜ} t)` of a point `t`.

This file: definitions, `beta` maps `|sd L|` into `|L|`, the order-theoretic description of the
superlevel gaps, and `beta (gamma t) = t`.
-/

noncomputable section

open Set Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace OSC

variable (L : OSC)

/-- The faces of `L`, the vertices of the subdivision. -/
abbrev Fc := {σ : Finset L.V // σ ∈ L.faces}

noncomputable instance : Fintype L.Fc := Fintype.ofFinite _

/-- Chains of faces. -/
def IsChain (Φ : Finset L.Fc) : Prop := ∀ a ∈ Φ, ∀ b ∈ Φ, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1

/-- **The barycentric subdivision.** -/
abbrev sd : OSC where
  V := L.Fc
  dec := Classical.decEq _
  faces := {Φ | Φ.Nonempty ∧ L.IsChain Φ}
  down := fun Φ hΦ Ψ hΨ hne => ⟨hne, fun a ha b hb => hΦ.2 a (hΨ ha) b (hΨ hb)⟩
  ne := fun Φ hΦ => hΦ.1

/-- The barycentre of a face. -/
def bary (σ : Finset L.V) : L.V → ℝ := fun v => if v ∈ σ then 1 / σ.card else 0

/-- The barycentre map `|sd L| → |L|`. -/
def beta (u : L.Fc → ℝ) : L.V → ℝ := fun v => ∑ σ : L.Fc, u σ * L.bary σ.1 v

lemma continuous_beta : Continuous L.beta := by
  refine continuous_pi fun v => continuous_finsetSum _ fun σ _ => ?_
  exact (continuous_apply σ).mul continuous_const

lemma sum_bary {σ : Finset L.V} (hσ : σ.Nonempty) : ∑ v, L.bary σ v = 1 := by
  simp only [bary]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hσ)
  field_simp

lemma bary_nonneg (σ : Finset L.V) (v : L.V) : 0 ≤ L.bary σ v := by
  simp only [bary]; split_ifs <;> positivity

lemma bary_pos {σ : Finset L.V} {v : L.V} (hv : v ∈ σ) : 0 < L.bary σ v := by
  simp only [bary, hv, ite_true]
  exact one_div_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hv⟩))

/-- In a chain, the members containing a point not in a member `σ` all contain `σ`. -/
lemma chain_of_not_mem {Φ : Finset L.Fc} (hΦ : L.IsChain Φ) {σ τ : L.Fc} (hσ : σ ∈ Φ)
    (hτ : τ ∈ Φ) {w : L.V} (hwσ : w ∉ σ.1) (hwτ : w ∈ τ.1) : σ.1 ⊆ τ.1 := by
  rcases hΦ σ hσ τ hτ with h | h
  · exact h
  · exact absurd (h hwτ) hwσ

/-- The union of a nonempty chain is one of its members. -/
lemma chain_exists_top {Φ : Finset L.Fc} (hne : Φ.Nonempty) (hΦ : L.IsChain Φ) :
    ∃ τ ∈ Φ, ∀ σ ∈ Φ, σ.1 ⊆ τ.1 := by
  classical
  obtain ⟨τ, hτ, hmax⟩ := Finset.exists_max_image Φ (fun σ => σ.1.card) hne
  refine ⟨τ, hτ, fun σ hσ => ?_⟩
  rcases hΦ σ hσ τ hτ with h | h
  · exact h
  · have := hmax σ hσ
    rw [Finset.eq_of_subset_of_card_le h this]

/-- `beta` maps the realization of the subdivision into that of `L`. -/
theorem beta_mem {u : L.Fc → ℝ} (hu : u ∈ L.sd.real) : L.beta u ∈ L.real := by
  classical
  obtain ⟨h0, h1, hf⟩ := hu
  have hsum : ∑ v, L.beta u v = 1 := by
    simp only [beta]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [L.sum_bary (L.ne _ σ.2), mul_one]
  refine ⟨fun v => Finset.sum_nonneg fun σ _ => mul_nonneg (h0 σ) (L.bary_nonneg _ v), hsum, ?_⟩
  -- the support is the top of the chain
  obtain ⟨hne, hch⟩ := hf
  obtain ⟨τ, hτ, htop⟩ := L.chain_exists_top hne hch
  have hτface : τ.1 ∈ L.faces := τ.2
  refine L.down τ.1 hτface _ (fun v hv => ?_) (L.supp_nonempty hsum)
  rw [mem_supp] at hv
  by_contra hvτ
  apply hv
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hσ : u σ = 0
  · rw [hσ, zero_mul]
  · have hσΦ : σ ∈ L.sd.supp u := (L.sd.mem_supp).2 hσ
    have hvσ : v ∉ σ.1 := fun h => hvτ (htop σ hσΦ h)
    simp [bary, hvσ]

/-! ## Superlevel gaps -/

variable {L}

/-- The minimum of `t` on a nonempty set. -/
def hiv (t : L.V → ℝ) (σ : Finset L.V) (hσ : σ.Nonempty) : ℝ := σ.inf' hσ t

/-- The maximum of `t` and `0` off a set. -/
def lov (t : L.V → ℝ) (σ : Finset L.V) : ℝ :=
  (insert 0 ((Finset.univ \ σ).image t)).max' (Finset.insert_nonempty _ _)

lemma le_lov {t : L.V → ℝ} {σ : Finset L.V} {w : L.V} (hw : w ∉ σ) : t w ≤ lov t σ :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [hw])))

lemma zero_le_lov (t : L.V → ℝ) (σ : Finset L.V) : 0 ≤ lov t σ :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma lov_cases (t : L.V → ℝ) (σ : Finset L.V) : lov t σ = 0 ∨ ∃ w ∉ σ, t w = lov t σ := by
  have := Finset.max'_mem (insert 0 ((Finset.univ \ σ).image t)) (Finset.insert_nonempty _ _)
  rw [← lov] at this
  rcases Finset.mem_insert.1 this with h | h
  · exact Or.inl h
  · obtain ⟨w, hw, he⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨w, by simpa using hw, he⟩

lemma hiv_le {t : L.V → ℝ} {σ : Finset L.V} (hσ : σ.Nonempty) {v : L.V} (hv : v ∈ σ) :
    hiv t σ hσ ≤ t v := Finset.inf'_le _ hv

lemma exists_hiv (t : L.V → ℝ) {σ : Finset L.V} (hσ : σ.Nonempty) : ∃ v ∈ σ, t v = hiv t σ hσ := by
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_inf' hσ t
  exact ⟨v, hv, he.symm⟩

/-- The superlevel gap of `t` at `σ`. -/
def gap (t : L.V → ℝ) (σ : L.Fc) : ℝ := max 0 (hiv t σ.1 (L.ne _ σ.2) - lov t σ.1)

lemma gap_nonneg (t : L.V → ℝ) (σ : L.Fc) : 0 ≤ gap t σ := le_max_left _ _

/-- The superlevel set `{w | c ≤ t w}`. -/
def sup_lvl (t : L.V → ℝ) (c : ℝ) : Finset L.V := Finset.univ.filter fun w => c ≤ t w

/-- A positive gap means the face is a superlevel set at a positive level. -/
lemma eq_sup_lvl_of_gap_pos {t : L.V → ℝ} {σ : L.Fc} (h : 0 < gap t σ) :
    σ.1 = sup_lvl t (hiv t σ.1 (L.ne _ σ.2)) ∧ lov t σ.1 < hiv t σ.1 (L.ne _ σ.2) := by
  have hlt : lov t σ.1 < hiv t σ.1 (L.ne _ σ.2) := by
    by_contra hle; push Not at hle
    have : gap t σ = 0 := by simp [gap, sub_nonpos.2 hle]
    linarith
  refine ⟨?_, hlt⟩
  ext w
  simp only [sup_lvl, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hw; exact hiv_le _ hw
  · intro hw
    by_contra hwσ
    have := le_lov (t := t) hwσ
    linarith

/-- The set of values of `t` together with `0`. -/
def vals (t : L.V → ℝ) : Finset ℝ := insert 0 (Finset.univ.image t)

/-- The predecessor of a value: the largest element of `vals t` strictly below `c`. -/
def predv (t : L.V → ℝ) (c : ℝ) : ℝ :=
  ((vals t).filter (· < c) ∪ {0}).max' (by simp)

/-- **Telescoping over a finite set of values.** -/
lemma telescope (B : Finset ℝ) (h0 : (0 : ℝ) ∈ B) (hnn : ∀ b ∈ B, 0 ≤ b)
    (pr : ℝ → ℝ) (hpr : ∀ c ∈ B, 0 < c → pr c ∈ B ∧ pr c < c ∧ ∀ b ∈ B, b < c → b ≤ pr c) :
    ∀ x ∈ B, ∑ c ∈ B.filter (fun c => 0 < c ∧ c ≤ x), (c - pr c) = x := by
  intro x hx
  induction hn : (B.filter (fun c => 0 < c ∧ c ≤ x)).card using Nat.strong_induction_on
    generalizing x with
  | _ n ih =>
  rcases (hnn x hx).eq_or_lt with hx0 | hxpos
  · subst hx0
    rw [Finset.sum_eq_zero]
    intro c hc
    simp only [Finset.mem_filter] at hc
    linarith [hc.2.1, hc.2.2]
  · obtain ⟨hyB, hyx, hymax⟩ := hpr x hx hxpos
    set y := pr x
    have hsplit : B.filter (fun c => 0 < c ∧ c ≤ x) =
        insert x (B.filter (fun c => 0 < c ∧ c ≤ y)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hc, hc0, hcx⟩
        rcases hcx.eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hc, hc0, hymax c hc hlt⟩
      · rintro (rfl | ⟨hc, hc0, hcy⟩)
        · exact ⟨hx, hxpos, le_rfl⟩
        · exact ⟨hc, hc0, hcy.trans hyx.le⟩
    have hnotin : x ∉ B.filter (fun c => 0 < c ∧ c ≤ y) := by
      simp only [Finset.mem_filter, not_and, not_le]; intro _ _; exact hyx
    rw [hsplit, Finset.sum_insert hnotin]
    have hcard : (B.filter (fun c => 0 < c ∧ c ≤ y)).card < n := by
      rw [← hn, hsplit, Finset.card_insert_of_notMem hnotin]; omega
    rw [ih _ hcard y hyB rfl]
    ring

variable {t : L.V → ℝ}

lemma vals_nonneg (ht : t ∈ L.real) : ∀ b ∈ vals t, 0 ≤ b := by
  intro b hb
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact le_rfl
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hb; exact ht.1 w

lemma predv_spec (ht : t ∈ L.real) {c : ℝ} (hc : 0 < c) :
    predv t c ∈ vals t ∧ predv t c < c ∧ ∀ b ∈ vals t, b < c → b ≤ predv t c := by
  have hmem := Finset.max'_mem ((vals t).filter (· < c) ∪ {0}) (by simp)
  rw [← predv] at hmem
  refine ⟨?_, ?_, fun b hb hbc => Finset.le_max' _ _ (by simp [hb, hbc])⟩
  · rcases Finset.mem_union.1 hmem with h | h
    · exact (Finset.mem_filter.1 h).1
    · rw [Finset.mem_singleton.1 h]; exact Finset.mem_insert_self _ _
  · rcases Finset.mem_union.1 hmem with h | h
    · exact (Finset.mem_filter.1 h).2
    · rw [Finset.mem_singleton.1 h]; exact hc

/-- The superlevel set at a positive value is a face. -/
lemma sup_lvl_face (ht : t ∈ L.real) {c : ℝ} (hc : 0 < c) (hcv : c ∈ vals t) :
    sup_lvl t c ∈ L.faces ∧ (sup_lvl t c).Nonempty := by
  have hne : (sup_lvl t c).Nonempty := by
    rcases Finset.mem_insert.1 hcv with h | h
    · exact absurd h hc.ne'
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
      exact ⟨w, by simp [sup_lvl, hw]⟩
  refine ⟨L.down _ ht.2.2 _ (fun w hw => ?_) hne, hne⟩
  rw [mem_supp]
  simp only [sup_lvl, Finset.mem_filter] at hw
  linarith [hw.2]

/-- The gap of a superlevel set at a positive value. -/
lemma gap_sup_lvl (ht : t ∈ L.real) {c : ℝ} (hc : 0 < c) (hcv : c ∈ vals t) :
    let S : L.Fc := ⟨sup_lvl t c, (sup_lvl_face ht hc hcv).1⟩
    hiv t S.1 (L.ne _ S.2) = c ∧ gap t S = c - predv t c := by
  intro S
  have hhi : hiv t S.1 (L.ne _ S.2) = c := by
    obtain ⟨v, hv, he⟩ := exists_hiv t (L.ne _ S.2)
    have h1 : c ≤ t v := by simpa [S, sup_lvl] using hv
    refine le_antisymm ?_ (he ▸ h1)
    rcases Finset.mem_insert.1 hcv with h | h
    · exact absurd h hc.ne'
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
      rw [← hw]; exact hiv_le _ (by simp [S, sup_lvl, hw])
  have hlo : lov t S.1 = predv t c := by
    obtain ⟨hpv, hplt, hpmax⟩ := predv_spec ht hc
    apply le_antisymm
    · rcases lov_cases t S.1 with h | ⟨w, hw, he⟩
      · rw [h]; exact (vals_nonneg ht) _ hpv
      · rw [← he]
        refine hpmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))) ?_
        simpa [S, sup_lvl] using hw
    · rcases Finset.mem_insert.1 hpv with h | h
      · rw [h]; exact zero_le_lov _ _
      · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
        rw [← hw]
        exact le_lov (by simp [S, sup_lvl, hw, hplt])
  refine ⟨hhi, ?_⟩
  simp only [gap, hhi, hlo]
  exact max_eq_right (sub_nonneg.2 (predv_spec ht hc).2.1.le)

lemma hiv_mem_vals (σ : L.Fc) : hiv t σ.1 (L.ne _ σ.2) ∈ vals t := by
  obtain ⟨w, -, hwe⟩ := exists_hiv t (L.ne _ σ.2)
  rw [← hwe]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- **`beta ∘ gamma = id`, coordinatewise.** -/
theorem sum_gap (ht : t ∈ L.real) (v : L.V) :
    ∑ σ : L.Fc, (if v ∈ σ.1 then gap t σ else 0) = t v := by
  classical
  have hval : t v ∈ vals t :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  rw [← telescope (vals t) (Finset.mem_insert_self _ _) (vals_nonneg ht) (predv t)
    (fun c _ hc => predv_spec ht hc) (t v) hval]
  rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun σ => 0 < gap t σ)
    (fun σ _ h => lt_of_le_of_ne (gap_nonneg t σ) (Ne.symm h)), Finset.filter_filter]
  refine Finset.sum_bij (fun σ _ => hiv t σ.1 (L.ne _ σ.2)) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨-, hlt⟩ := eq_sup_lvl_of_gap_pos hσ.2
    exact Finset.mem_filter.2 ⟨hiv_mem_vals σ, lt_of_le_of_lt (zero_le_lov _ _) hlt,
      hiv_le _ hσ.1⟩
  · intro σ₁ h₁ σ₂ h₂ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    apply Subtype.ext
    calc σ₁.1 = sup_lvl t (hiv t σ₁.1 (L.ne _ σ₁.2)) := (eq_sup_lvl_of_gap_pos h₁.2).1
      _ = sup_lvl t (hiv t σ₂.1 (L.ne _ σ₂.2)) := by rw [he]
      _ = σ₂.1 := (eq_sup_lvl_of_gap_pos h₂.2).1.symm
  · intro c hc
    obtain ⟨hcv, hc0, hcle⟩ := Finset.mem_filter.1 hc
    obtain ⟨hhi, hg⟩ := gap_sup_lvl ht hc0 hcv
    refine ⟨⟨sup_lvl t c, (sup_lvl_face ht hc0 hcv).1⟩, ?_, hhi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp [sup_lvl, hcle], ?_⟩
    rw [hg]; exact sub_pos.2 (predv_spec ht hc0).2.1
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨heq, hlt⟩ := eq_sup_lvl_of_gap_pos hσ.2
    have hpos : 0 < hiv t σ.1 (L.ne _ σ.2) := lt_of_le_of_lt (zero_le_lov _ _) hlt
    have := (gap_sup_lvl ht hpos (hiv_mem_vals σ)).2
    have hS : (⟨sup_lvl t (hiv t σ.1 (L.ne _ σ.2)), (sup_lvl_face ht hpos (hiv_mem_vals σ)).1⟩ :
        L.Fc) = σ := Subtype.ext heq.symm
    rw [hS] at this
    exact this

variable (L) in
/-- The inverse of the barycentre map: superlevel gaps scaled by face size. -/
def gamma (t : L.V → ℝ) : L.Fc → ℝ := fun σ => σ.1.card * gap t σ

lemma card_pos (σ : L.Fc) : (0 : ℝ) < σ.1.card := Nat.cast_pos.2 (Finset.card_pos.2 (L.ne _ σ.2))

lemma mul_bary (σ : L.Fc) (x : ℝ) (v : L.V) :
    σ.1.card * x * L.bary σ.1 v = if v ∈ σ.1 then x else 0 := by
  have := (card_pos σ).ne'
  simp only [bary]; split_ifs
  · field_simp
  · simp

theorem beta_gamma (ht : t ∈ L.real) : L.beta (L.gamma t) = t := by
  funext v
  simp only [beta, gamma, mul_bary]
  exact sum_gap ht v

lemma sup_lvl_anti {c c' : ℝ} (h : c ≤ c') : sup_lvl t c' ⊆ sup_lvl t c := by
  intro w hw; simp only [sup_lvl, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, h.trans hw.2⟩

theorem gamma_mem (ht : t ∈ L.real) : L.gamma t ∈ L.sd.real := by
  classical
  have hsum : ∑ σ, L.gamma t σ = 1 := by
    have h1 : ∑ σ, L.gamma t σ = ∑ v, L.beta (L.gamma t) v := by
      simp only [beta]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_sum, L.sum_bary (L.ne _ σ.2), mul_one]
    rw [h1, beta_gamma ht, ht.2.1]
  refine ⟨fun σ => mul_nonneg (card_pos σ).le (gap_nonneg t σ), hsum,
    L.sd.supp_nonempty hsum, ?_⟩
  intro σ hσ τ hτ
  have hσ' : 0 < gap t σ := lt_of_le_of_ne (gap_nonneg t σ) fun h => by
    have := (L.sd.mem_supp).1 hσ; simp [gamma, ← h] at this
  have hτ' : 0 < gap t τ := lt_of_le_of_ne (gap_nonneg t τ) fun h => by
    have := (L.sd.mem_supp).1 hτ; simp [gamma, ← h] at this
  rw [(eq_sup_lvl_of_gap_pos hσ').1, (eq_sup_lvl_of_gap_pos hτ').1]
  rcases le_total (hiv t σ.1 (L.ne _ σ.2)) (hiv t τ.1 (L.ne _ τ.2)) with h | h
  · exact Or.inr (sup_lvl_anti h)
  · exact Or.inl (sup_lvl_anti h)

/-! ## The inverse identity -/

section inverse

variable {u : L.Fc → ℝ} (hu : u ∈ L.sd.real)
include hu

/-- The weight of a face in `beta u`. -/
def wt (u : L.Fc → ℝ) (σ : L.Fc) : ℝ := u σ / σ.1.card

lemma beta_eq_sum (v : L.V) :
    L.beta u v = ∑ σ ∈ (L.sd.supp u).filter (fun σ => v ∈ σ.1), wt u σ := by
  classical
  simp only [beta, wt]
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ (L.sd.supp u))]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [bary]; split_ifs <;> ring
  · intro σ _ hσ
    have : u σ = 0 := by by_contra h; exact hσ ((L.sd.mem_supp).2 h)
    simp [this]

lemma wt_nonneg (σ : L.Fc) : 0 ≤ wt u σ := div_nonneg (hu.1 σ) (card_pos σ).le

lemma wt_pos {σ : L.Fc} (hσ : σ ∈ L.sd.supp u) : 0 < wt u σ :=
  div_pos (lt_of_le_of_ne (hu.1 σ) (Ne.symm ((L.sd.mem_supp).1 hσ))) (card_pos σ)

lemma isChain_supp : L.IsChain (L.sd.supp u) := hu.2.2.2

/-- Points outside a member of the chain weigh strictly less than points inside it. -/
lemma beta_add_wt_le {σ : L.Fc} (hσ : σ ∈ L.sd.supp u) {v x : L.V} (hv : v ∈ σ.1)
    (hx : x ∉ σ.1) : L.beta u x + wt u σ ≤ L.beta u v := by
  classical
  rw [beta_eq_sum hu, beta_eq_sum hu]
  have hsub : (L.sd.supp u).filter (fun τ => x ∈ τ.1) ⊆
      ((L.sd.supp u).filter (fun τ => v ∈ τ.1)).erase σ := by
    intro τ hτ
    simp only [Finset.mem_filter] at hτ
    have h1 := L.chain_of_not_mem (isChain_supp hu) hσ hτ.1 hx hτ.2
    refine Finset.mem_erase.2 ⟨fun he => hx (he ▸ hτ.2), Finset.mem_filter.2 ⟨hτ.1, h1 hv⟩⟩
  have hmem : σ ∈ (L.sd.supp u).filter (fun τ => v ∈ τ.1) := Finset.mem_filter.2 ⟨hσ, hv⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ => wt_nonneg hu τ
  have h2 := Finset.sum_erase_add _ (wt u) hmem
  linarith

/-- A positive gap of `beta u` occurs only at members of the chain. -/
lemma mem_supp_of_gap_pos {σ : L.Fc} (h : 0 < gap (L.beta u) σ) : σ ∈ L.sd.supp u := by
  classical
  obtain ⟨heq, hlt⟩ := eq_sup_lvl_of_gap_pos h
  set c := hiv (L.beta u) σ.1 (L.ne _ σ.2)
  have hc0 : 0 < c := lt_of_le_of_lt (zero_le_lov _ _) hlt
  obtain ⟨v₀, hv₀σ, hv₀⟩ := exists_hiv (L.beta u) (L.ne _ σ.2)
  set M := (L.sd.supp u).filter (fun τ => v₀ ∈ τ.1)
  have hMne : M.Nonempty := by
    by_contra hM
    rw [Finset.not_nonempty_iff_eq_empty] at hM
    have : L.beta u v₀ = 0 := by
      rw [beta_eq_sum hu]; change ∑ τ ∈ M, wt u τ = 0; rw [hM, Finset.sum_empty]
    rw [hv₀] at this; exact hc0.ne' this
  obtain ⟨σ₀, hσ₀M, hmin⟩ := Finset.exists_min_image M (fun τ => τ.1.card) hMne
  have hσ₀ := (Finset.mem_filter.1 hσ₀M)
  -- every member containing `v₀` contains `σ₀`
  have hup : ∀ τ ∈ M, σ₀.1 ⊆ τ.1 := by
    intro τ hτ
    rcases (isChain_supp hu) σ₀ hσ₀.1 τ (Finset.mem_filter.1 hτ).1 with h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h (hmin τ hτ)]
  have hEq : σ₀.1 = σ.1 := by
    apply Finset.Subset.antisymm
    · intro w hw
      rw [heq]
      simp only [sup_lvl, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show c = L.beta u v₀ from hv₀.symm, beta_eq_sum hu, beta_eq_sum hu]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_) fun τ _ _ => wt_nonneg hu τ
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hτ).1, hup τ hτ hw⟩
    · intro w hw
      by_contra hwσ₀
      have h1 := beta_add_wt_le hu hσ₀.1 hσ₀.2 hwσ₀
      have h2 := wt_pos hu hσ₀.1
      have h3 : c ≤ L.beta u w := by
        have := heq ▸ hw
        simpa [sup_lvl] using this
      rw [hv₀] at h1
      linarith
  have : σ₀ = σ := Subtype.ext hEq
  rw [← this]; exact hσ₀.1

/-- The gap of `beta u` at a member of the chain is its weight. -/
lemma gap_eq_wt {σ : L.Fc} (hσ : σ ∈ L.sd.supp u) : gap (L.beta u) σ = wt u σ := by
  classical
  set Up := (L.sd.supp u).filter (fun τ => σ.1 ⊆ τ.1)
  -- a point of `σ` lying in no smaller member
  set P := (L.sd.supp u).filter (fun τ => τ.1 ⊂ σ.1)
  have hvmin : ∃ v ∈ σ.1, ∀ τ ∈ L.sd.supp u, v ∈ τ.1 → σ.1 ⊆ τ.1 := by
    by_cases hP : P.Nonempty
    · obtain ⟨τ₀, hτ₀, hmax⟩ := Finset.exists_max_image P (fun τ => τ.1.card) hP
      have hτ₀' := Finset.mem_filter.1 hτ₀
      obtain ⟨v, hvσ, hvτ₀⟩ := Finset.exists_of_ssubset hτ₀'.2
      refine ⟨v, hvσ, fun τ hτ hvτ => ?_⟩
      rcases (isChain_supp hu) σ hσ τ hτ with h | h
      · exact h
      · rcases h.eq_or_ssubset with he | hss
        · rw [he]
        · exfalso
          have hτP : τ ∈ P := Finset.mem_filter.2 ⟨hτ, hss⟩
          rcases (isChain_supp hu) τ hτ τ₀ hτ₀'.1 with h' | h'
          · exact hvτ₀ (h' hvτ)
          · have := hmax τ hτP
            rw [← Finset.eq_of_subset_of_card_le h' this] at hvτ
            exact hvτ₀ hvτ
    · obtain ⟨v, hv⟩ := L.ne _ σ.2
      refine ⟨v, hv, fun τ hτ hvτ => ?_⟩
      rcases (isChain_supp hu) σ hσ τ hτ with h | h
      · exact h
      · rcases h.eq_or_ssubset with he | hss
        · rw [he]
        · exact absurd ⟨τ, Finset.mem_filter.2 ⟨hτ, hss⟩⟩ hP
  obtain ⟨v, hvσ, hvup⟩ := hvmin
  have hMv : (L.sd.supp u).filter (fun τ => v ∈ τ.1) = Up := by
    ext τ
    simp only [Finset.mem_filter, Up]
    exact ⟨fun h => ⟨h.1, hvup τ h.1 h.2⟩, fun h => ⟨h.1, h.2 hvσ⟩⟩
  have hhi : hiv (L.beta u) σ.1 (L.ne _ σ.2) = ∑ τ ∈ Up, wt u τ := by
    apply le_antisymm
    · rw [← hMv, ← beta_eq_sum hu]; exact hiv_le _ hvσ
    · obtain ⟨v', hv', he⟩ := exists_hiv (L.beta u) (L.ne _ σ.2)
      rw [← he, beta_eq_sum hu]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_) fun τ _ _ => wt_nonneg hu τ
      have := Finset.mem_filter.1 hτ
      exact Finset.mem_filter.2 ⟨this.1, this.2 hv'⟩
  set Up' := Up.erase σ
  have hσUp : σ ∈ Up := Finset.mem_filter.2 ⟨hσ, subset_rfl⟩
  have hlo : lov (L.beta u) σ.1 = ∑ τ ∈ Up', wt u τ := by
    have hbound : ∀ x ∉ σ.1, L.beta u x ≤ ∑ τ ∈ Up', wt u τ := by
      intro x hx
      rw [beta_eq_sum hu]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_) fun τ _ _ => wt_nonneg hu τ
      have := Finset.mem_filter.1 hτ
      refine Finset.mem_erase.2 ⟨fun he => hx (he ▸ this.2), Finset.mem_filter.2 ⟨this.1,
        L.chain_of_not_mem (isChain_supp hu) hσ this.1 hx this.2⟩⟩
    have hnn : 0 ≤ ∑ τ ∈ Up', wt u τ := Finset.sum_nonneg fun τ _ => wt_nonneg hu τ
    apply le_antisymm
    · rcases lov_cases (L.beta u) σ.1 with h | ⟨w, hw, he⟩
      · rw [h]; exact hnn
      · rw [← he]; exact hbound w hw
    · by_cases hne : Up'.Nonempty
      · obtain ⟨σp, hσp, hmin⟩ := Finset.exists_min_image Up' (fun τ => τ.1.card) hne
        have hσp' := Finset.mem_erase.1 hσp
        have hσp'' := Finset.mem_filter.1 hσp'.2
        have hss : σ.1 ⊂ σp.1 := Finset.ssubset_iff_subset_ne.2 ⟨hσp''.2, fun he =>
          hσp'.1 (Subtype.ext he.symm)⟩
        obtain ⟨x, hxp, hxσ⟩ := Finset.exists_of_ssubset hss
        refine le_trans ?_ (le_lov hxσ)
        rw [beta_eq_sum hu]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_) fun τ _ _ => wt_nonneg hu τ
        have hτ' := Finset.mem_erase.1 hτ
        have hτ'' := Finset.mem_filter.1 hτ'.2
        refine Finset.mem_filter.2 ⟨hτ''.1, ?_⟩
        rcases (isChain_supp hu) σp hσp''.1 τ hτ''.1 with h | h
        · exact h hxp
        · rw [Finset.eq_of_subset_of_card_le h (hmin τ hτ)]; exact hxp
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sum_empty]; exact zero_le_lov _ _
  rw [gap, hhi, hlo, ← Finset.add_sum_erase _ _ hσUp, add_sub_cancel_right]
  exact max_eq_right (wt_nonneg hu σ)

/-- **`gamma ∘ beta = id`.** -/
theorem gamma_beta : L.gamma (L.beta u) = u := by
  funext σ
  simp only [gamma]
  by_cases hσ : σ ∈ L.sd.supp u
  · rw [gap_eq_wt hu hσ, wt]; field_simp [(card_pos σ).ne']
  · have hu0 : u σ = 0 := by by_contra h; exact hσ ((L.sd.mem_supp).2 h)
    have hg : gap (L.beta u) σ = 0 := by
      by_contra h
      exact hσ (mem_supp_of_gap_pos hu (lt_of_le_of_ne (gap_nonneg _ σ) (Ne.symm h)))
    rw [hg, hu0, mul_zero]

end inverse

variable (L) in
/-- **The barycentric homeomorphism `|sd L| ≃ₜ |L|`.** -/
def sdHomeo : L.sd.real ≃ₜ L.real :=
  haveI : CompactSpace L.sd.real := isCompact_iff_compactSpace.1 L.sd.isCompact_real
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := fun u => ⟨L.beta u.1, L.beta_mem u.2⟩
      invFun := fun t => ⟨L.gamma t.1, gamma_mem t.2⟩
      left_inv := fun u => Subtype.ext (gamma_beta u.2)
      right_inv := fun t => Subtype.ext (beta_gamma t.2) })
    ((L.continuous_beta.comp continuous_subtype_val).subtype_mk _)

lemma sdHomeo_apply (u : L.sd.real) : (L.sdHomeo u).1 = L.beta u.1 := rfl

/-- **Open simplices of the subdivision lie in open simplices of `L`**: the open simplex of a
chain maps into the open simplex of its top member. -/
theorem supp_beta {u : L.Fc → ℝ} (hu : u ∈ L.sd.real) {τ : L.Fc} (hτ : τ ∈ L.sd.supp u)
    (htop : ∀ σ ∈ L.sd.supp u, σ.1 ⊆ τ.1) : L.supp (L.beta u) = τ.1 := by
  classical
  ext v
  rw [mem_supp]
  constructor
  · intro hv
    by_contra hvτ
    apply hv
    rw [beta_eq_sum hu]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    exact absurd (htop σ (Finset.mem_filter.1 hσ).1 (Finset.mem_filter.1 hσ).2) hvτ
  · intro hvτ
    have hpos : 0 < L.beta u v := by
      rw [beta_eq_sum hu]
      exact Finset.sum_pos' (fun σ _ => wt_nonneg hu σ)
        ⟨τ, Finset.mem_filter.2 ⟨hτ, hvτ⟩, wt_pos hu hτ⟩
    exact hpos.ne'

end OSC

end StableAdams.ConnectiveComplexKTheory.SingularLocal
