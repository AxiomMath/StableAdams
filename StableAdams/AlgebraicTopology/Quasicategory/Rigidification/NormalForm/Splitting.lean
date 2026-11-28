module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.FlaggedSimplex
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Face invariance and the splitting lemma for the normal form

* `normB_pull_same`: the normal form of a face `g^*(σ, F)` (`g` mono, endpoints in the joint
  set) depends only on the vertices of the top set lying in the image of `g`;
* `normB_split`: **splitting at any joint** `j ∈ U₀`, `normB (σ, F) = normB(σ|[0,j]) ++ normB(σ|[j,n])`.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

universe u

variable {K : SSet.{u}}

lemma comp_apply' {a b c : ℕ} (g : ⦋a⦌ ⟶ ⦋b⦌) (e : ⦋b⦌ ⟶ ⦋c⦌) (t : Fin (a + 1)) :
    (g ≫ e).toOrderHom t = e.toOrderHom (g.toOrderHom t) := rfl

/-- `omega` after unfolding values of explicit `Fin` literals and `SimplexCategory.len`. -/
macro "vo" : tactic => `(tactic| first
  | omega
  | (simp only [SimplexCategory.len_mk, Fin.val_mk, Fin.val_last, Fin.val_zero, ivl_val,
      comp_apply'] <;> omega)
  | (simp only [SimplexCategory.len_mk, Fin.val_mk, Fin.val_last, Fin.val_zero, ivl_val,
      comp_apply'] at * <;> omega))

lemma embU_zero_min {n : ℕ} (W : Finset (Fin (n + 1))) (hW : W.Nonempty) :
    (embU W hW).toOrderHom 0 = W.min' hW := by
  rw [embU_apply]
  have hk : W.card = W.card - 1 + 1 := by have := hW.card_pos; omega
  exact (congrArg _ (Fin.ext rfl)).trans (Finset.orderEmbOfFin_zero (s := W) hk (Nat.succ_pos _))

lemma embU_last_max {n : ℕ} (W : Finset (Fin (n + 1))) (hW : W.Nonempty) :
    (embU W hW).toOrderHom (Fin.last _) = W.max' hW := by
  rw [embU_apply]
  have hk : W.card = W.card - 1 + 1 := by have := hW.card_pos; omega
  refine (congrArg _ (Fin.ext ?_)).trans (Finset.orderEmbOfFin_last (s := W) hk (Nat.succ_pos _))
  simp

lemma embU_zero_eq {n b : ℕ} (W : Finset (Fin (n + 1))) (hW : W.Nonempty) (g : ⦋b⦌ ⟶ ⦋n⦌)
    (hg : g.toOrderHom 0 ∈ W) (hWg : ∀ s ∈ W, ∃ t, g.toOrderHom t = s) :
    (embU W hW).toOrderHom 0 = g.toOrderHom 0 := by
  rw [embU_zero_min]
  refine le_antisymm (Finset.min'_le _ _ hg) ?_
  obtain ⟨t, ht⟩ := hWg _ (Finset.min'_mem W hW)
  rw [← ht]
  exact g.toOrderHom.monotone (Fin.zero_le t)

lemma embU_last_eq {n b : ℕ} (W : Finset (Fin (n + 1))) (hW : W.Nonempty) (g : ⦋b⦌ ⟶ ⦋n⦌)
    (hg : g.toOrderHom (Fin.last b) ∈ W) (hWg : ∀ s ∈ W, ∃ t, g.toOrderHom t = s) :
    (embU W hW).toOrderHom (Fin.last _) = g.toOrderHom (Fin.last b) := by
  rw [embU_last_max]
  refine le_antisymm ?_ (Finset.le_max' _ _ hg)
  obtain ⟨t, ht⟩ := hWg _ (Finset.max'_mem W hW)
  rw [← ht]
  exact g.toOrderHom.monotone (Fin.le_last t)

/-- The normal form of a face is the normal form of the face on the visible top vertices. -/
theorem normB_pull_canon {n b q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) (g : ⦋b⦌ ⟶ ⦋n⦌) [Mono g] (h0 hl)
    (W : Finset (Fin (n + 1))) (hWne : W.Nonempty)
    (hW : ∀ s, s ∈ W ↔ s ∈ F.top ∧ ∃ t, g.toOrderHom t = s) (h0W hlW) :
    normB b (K.map g.op σ) (F.pull g h0 hl) =
      normB (W.card - 1) (K.map (embU W hWne).op σ) (F.pull (embU W hWne) h0W hlW) := by
  obtain ⟨e₁, he₁⟩ := exists_factor g (embU W hWne) fun t => ((hW _).1 (embU_mem W hWne t)).2
  have : Mono e₁ := mono_of_mono_fac he₁
  have h0' : e₁.toOrderHom 0 ∈ (F.pull g h0 hl).S 0 := by
    rw [Fl.mem_pull, ← comp_apply', he₁]; exact h0W
  have hl' : e₁.toOrderHom (Fin.last _) ∈ (F.pull g h0 hl).S 0 := by
    rw [Fl.mem_pull, ← comp_apply', he₁]; exact hlW
  rw [← normB_restrict (K.map g.op σ) (F.pull g h0 hl) e₁ (fun s hs => ?_) h0' hl',
    normB_pull_pull σ F g e₁ h0 hl h0' hl' (by rw [he₁]; exact h0W) (by rw [he₁]; exact hlW)]
  · exact normB_congr σ F he₁ _ _ _ _
  · have hs' : g.toOrderHom s ∈ W := (hW _).2 ⟨(F.mem_pull g h0 hl _ s).1 hs, s, rfl⟩
    obtain ⟨t, ht⟩ := mem_range_embU W hWne hs'
    refine ⟨t, inj_of_mono g ?_⟩
    rw [← comp_apply', he₁, ht]

/-- **Face invariance**: two faces with the same visible top vertices have the same normal form. -/
theorem normB_pull_same {n b₁ b₂ q : ℕ} (σ : K _⦋n⦌) (F : Fl n q) (g₁ : ⦋b₁⦌ ⟶ ⦋n⦌) [Mono g₁]
    (g₂ : ⦋b₂⦌ ⟶ ⦋n⦌) [Mono g₂] (h0₁ hl₁ h0₂ hl₂)
    (h : ∀ s ∈ F.top, (∃ t, g₁.toOrderHom t = s) ↔ (∃ t, g₂.toOrderHom t = s)) :
    normB b₁ (K.map g₁.op σ) (F.pull g₁ h0₁ hl₁) = normB b₂ (K.map g₂.op σ) (F.pull g₂ h0₂ hl₂) := by
  classical
  let W := F.top.filter fun s => ∃ t, g₁.toOrderHom t = s
  have hW₁ : ∀ s, s ∈ W ↔ s ∈ F.top ∧ ∃ t, g₁.toOrderHom t = s := fun s => by simp [W]
  have hW₂ : ∀ s, s ∈ W ↔ s ∈ F.top ∧ ∃ t, g₂.toOrderHom t = s := fun s => by
    rw [hW₁]
    exact ⟨fun ⟨hs, h'⟩ => ⟨hs, (h s hs).1 h'⟩, fun ⟨hs, h'⟩ => ⟨hs, (h s hs).2 h'⟩⟩
  have hg0 : g₁.toOrderHom 0 ∈ W := (hW₁ _).2 ⟨F.bot_le_top h0₁, 0, rfl⟩
  have hgl : g₁.toOrderHom (Fin.last _) ∈ W := (hW₁ _).2 ⟨F.bot_le_top hl₁, _, rfl⟩
  have hne : W.Nonempty := ⟨_, hg0⟩
  have hWg : ∀ s ∈ W, ∃ t, g₁.toOrderHom t = s := fun s hs => ((hW₁ s).1 hs).2
  have h0W : (embU W hne).toOrderHom 0 ∈ F.S 0 := by
    rw [embU_zero_eq W hne g₁ hg0 hWg]; exact h0₁
  have hlW : (embU W hne).toOrderHom (Fin.last _) ∈ F.S 0 := by
    rw [embU_last_eq W hne g₁ hgl hWg]; exact hl₁
  rw [normB_pull_canon σ F g₁ h0₁ hl₁ W hne hW₁ h0W hlW,
    normB_pull_canon σ F g₂ h0₂ hl₂ W hne hW₂ h0W hlW]

lemma normB_dim0 {d q : ℕ} (hd : d = 0) (σ : K _⦋d⦌) (F : Fl d q) : normB d σ F = [] := by
  subst hd; exact normB_zero σ F

lemma ivl_range (a d n : ℕ) (h : a + d ≤ n) (s : Fin (n + 1)) :
    (∃ t, (ivl a d n h).toOrderHom t = s) ↔ a ≤ s.val ∧ s.val ≤ a + d := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [ivl_val]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨s.val - a, by vo⟩, Fin.ext ?_⟩
    rw [ivl_val]
    change a + (s.val - a) = s.val
    omega

lemma ivl_comp_range {a d r n : ℕ} (h : a + d ≤ r) (e : ⦋r⦌ ⟶ ⦋n⦌) (s : Fin (n + 1)) :
    (∃ t, (ivl a d r h ≫ e).toOrderHom t = s) ↔
      ∃ v : Fin (r + 1), a ≤ v.val ∧ v.val ≤ a + d ∧ e.toOrderHom v = s := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, by simp only [ivl_val]; omega, by simp only [ivl_val]; omega, rfl⟩
  · rintro ⟨v, h1, h2, rfl⟩
    obtain ⟨t, ht⟩ := (ivl_range a d r h v).2 ⟨h1, h2⟩
    exact ⟨t, by rw [comp_apply', ht]⟩

/-- **The splitting lemma**: the normal form splits at any joint. -/
theorem normB_split {q : ℕ} (n : ℕ) (σ : K _⦋n⦌) (F : Fl n q) (j : Fin (n + 1)) (k : ℕ)
    (hjk : j.val + k = n) (hj : j ∈ F.bot) :
    normB n σ F =
      normB j.val (K.map (ivl 0 j.val n (by vo)).op σ) (F.lp j hj) ++
        normB k (K.map (ivl j.val k n (by vo)).op σ) (F.rp j k hjk hj) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  by_cases hj0 : j.val = 0
  · rw [normB_dim0 hj0, List.nil_append]
    refine (normB_restrict σ F (ivl j.val k n (by vo)) (fun s _ => ?_) _ _).symm
    exact (ivl_range _ _ _ _ s).2 ⟨by vo, by vo⟩
  by_cases hk0 : k = 0
  · rw [normB_dim0 hk0, List.append_nil]
    refine (normB_restrict σ F (ivl 0 j.val n (by vo)) (fun s _ => ?_) _ _).symm
    exact (ivl_range _ _ _ _ s).2 ⟨by vo, by vo⟩
  by_cases hU : F.top = Finset.univ
  · have hJ : F.intJ.Nonempty := ⟨j, (F.mem_intJ j).2 ⟨hj, by vo, by vo⟩⟩
    have hspec := F.jn_spec hJ
    have hle : F.jn hJ ≤ j := F.jn_le hJ ((F.mem_intJ j).2 ⟨hj, by vo, by vo⟩)
    rw [normB_J σ F hU hJ]
    by_cases hjj : F.jn hJ = j
    · subst hjj
      have hk : k = n - (F.jn hJ).val := by vo
      subst hk
      rfl
    have hlt : (F.jn hJ).val < j.val := lt_of_le_of_ne hle (fun h => hjj (Fin.ext h))
    -- split the right part at `j - j₀`
    have hmemB : (⟨j.val - (F.jn hJ).val, by vo⟩ : Fin (n - (F.jn hJ).val + 1)) ∈
        (F.rp (F.jn hJ) (n - (F.jn hJ).val) (by vo) hspec.1).bot := by
      rw [Fl.mem_rp]; exact memv (by vo) hj
    rw [ih (n - (F.jn hJ).val) (by vo) _ _ _ k (by vo) hmemB]
    -- split the left part of the right side at `j₀`
    have hmemC : (⟨(F.jn hJ).val, by vo⟩ : Fin (j.val + 1)) ∈ (F.lp j hj).bot := by
      rw [Fl.mem_lp]; exact memv (by simp only) hspec.1
    rw [ih j.val (by vo) _ _ _ (j.val - (F.jn hJ).val) (by vo) hmemC,
      List.append_assoc]
    simp only [lp_eq, rp_eq]
    congr 1
    · rw [normB_pull_pull σ F _ _ _ _ _ _ (memv (by vo) F.h0) (memv (by vo) hspec.1)]
      refine normB_pull_same σ F _ _ _ _ _ _ fun s _ => ?_
      rw [ivl_range, ivl_comp_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨s.val, by vo⟩, by vo, by vo, Fin.ext (by simp)⟩
      · rintro ⟨v, h1, h2, rfl⟩
        simp only [ivl_val]; omega
    congr 1
    · rw [normB_pull_pull σ F _ _ _ _ _ _ (memv (by vo) hspec.1) (memv (by vo) hj),
        normB_pull_pull σ F _ _ _ _ _ _ (memv (by vo) hspec.1) (memv (by vo) hj)]
      refine normB_pull_same σ F _ _ _ _ _ _ fun s _ => ?_
      rw [ivl_comp_range, ivl_comp_range]
      constructor
      · rintro ⟨v, h1, h2, rfl⟩
        exact ⟨⟨(F.jn hJ).val + v.val, by vo⟩, by vo, by vo,
          Fin.ext (by simp)⟩
      · rintro ⟨v, h1, h2, rfl⟩
        exact ⟨⟨v.val - (F.jn hJ).val, by vo⟩, by vo, by vo,
          Fin.ext (by simp only [ivl_val]; omega)⟩
    · rw [normB_pull_pull σ F _ _ _ _ _ _ (memv (by vo) hj) (memv (by vo) F.hl)]
      refine normB_pull_same σ F _ _ _ _ _ _ fun s _ => ?_
      rw [ivl_comp_range, ivl_range]
      constructor
      · rintro ⟨v, h1, h2, rfl⟩
        simp only [ivl_val]; omega
      · rintro ⟨h1, h2⟩
        exact ⟨⟨s.val - (F.jn hJ).val, by vo⟩, by vo, by vo,
          Fin.ext (by simp only [ivl_val]; omega)⟩
  · -- restrict to the top set first
    rw [normB_ne σ F hU]
    obtain ⟨j', hj''⟩ : ∃ j' : Fin (F.top.card - 1 + 1), F.eU.toOrderHom j' = j :=
      mem_range_embU F.top F.top_ne (F.bot_le_top hj)
    have hmem : j' ∈ F.restr.bot := by
      rw [restr_eq, Fl.mem_pull, hj'']; exact hj
    have h1 : F.top.card < (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := F.top_ne.card_pos
    have hsm := strictMono_of_mono F.eU
    have hj'le : j'.val ≤ F.top.card - 1 := by have := j'.isLt; omega
    rw [ih (F.top.card - 1) (by vo) _ _ j' (F.top.card - 1 - j'.val) (by vo) hmem]
    simp only [lp_eq, rp_eq, restr_eq]
    congr 1
    · have e0 : (ivl 0 j'.val (F.top.card - 1) (by vo)).toOrderHom 0 = 0 := Fin.ext (by simp)
      have el : (ivl 0 j'.val (F.top.card - 1) (by vo)).toOrderHom (Fin.last _) = j' :=
        Fin.ext (by simp)
      rw [normB_pull_pull σ F _ _ _ _ _ _ (by rw [comp_apply', e0, Fl.eU_zero]; exact F.h0)
        (by rw [comp_apply', el, hj'']; exact hj)]
      refine normB_pull_same σ F _ _ _ _ _ _ fun s hs => ?_
      rw [ivl_comp_range, ivl_range]
      constructor
      · rintro ⟨v, -, hv, rfl⟩
        refine ⟨Nat.zero_le _, ?_⟩
        have : v ≤ j' := Fin.le_iff_val_le_val.2 (by vo)
        have := hsm.monotone this
        rw [hj''] at this
        rw [zero_add]
        exact Fin.le_iff_val_le_val.1 this
      · rintro ⟨-, hs2⟩
        obtain ⟨v, rfl⟩ : ∃ v : Fin (F.top.card - 1 + 1), F.eU.toOrderHom v = s :=
          mem_range_embU F.top F.top_ne hs
        refine ⟨v, Nat.zero_le _, ?_, rfl⟩
        have : F.eU.toOrderHom v ≤ F.eU.toOrderHom j' := by
          rw [hj'']; exact Fin.le_iff_val_le_val.2 (by vo)
        have := Fin.le_iff_val_le_val.1 (hsm.le_iff_le.1 this)
        rw [zero_add]; exact this
    · have e0 : (ivl j'.val (F.top.card - 1 - j'.val) (F.top.card - 1) (by vo)).toOrderHom 0 = j' :=
        Fin.ext (by simp)
      have el : (ivl j'.val (F.top.card - 1 - j'.val) (F.top.card - 1) (by vo)).toOrderHom
          (Fin.last _) = Fin.last _ := Fin.ext (by vo)
      rw [normB_pull_pull σ F _ _ _ _ _ _ (by rw [comp_apply', e0, hj'']; exact hj)
        (by rw [comp_apply', el, Fl.eU_last]; exact F.hl)]
      refine normB_pull_same σ F _ _ _ _ _ _ fun s hs => ?_
      rw [ivl_comp_range, ivl_range]
      constructor
      · rintro ⟨v, hv, -, rfl⟩
        refine ⟨?_, by rw [hjk]; exact Nat.le_of_lt_succ (F.eU.toOrderHom v).isLt⟩
        have : j' ≤ v := Fin.le_iff_val_le_val.2 (by vo)
        have := hsm.monotone this
        rw [hj''] at this
        exact Fin.le_iff_val_le_val.1 this
      · rintro ⟨hs1, -⟩
        obtain ⟨v, rfl⟩ : ∃ v : Fin (F.top.card - 1 + 1), F.eU.toOrderHom v = s :=
          mem_range_embU F.top F.top_ne hs
        refine ⟨v, ?_, by have := v.isLt; omega, rfl⟩
        have : F.eU.toOrderHom j' ≤ F.eU.toOrderHom v := by
          rw [hj'']; exact Fin.le_iff_val_le_val.2 hs1
        exact Fin.le_iff_val_le_val.1 (hsm.le_iff_le.1 this)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
