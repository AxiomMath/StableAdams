module

public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Ordinal surjections as subsets

For
`T ⊆ {1, …, n}` (encoded as `T : Finset (Fin n)`, `t ↔ t + 1`):

* `sig T : [n] ↠ [|T|]`, `sig T (j) = #{t ∈ T : t + 1 ≤ j}`, a surjection (`epi_sig`);
* every ordinal surjection `σ : [n] ↠ [k]` is of this form for its step set
  `steps σ = {t : σ(t) < σ(t + 1)}` (`val_eq_cnt`, `card_steps`);
* `T ⊆ T'` iff `sig T` factors through `sig T'` (`le_of_fac`, `rho`, `sig_rho`).
-/

open CategoryTheory Simplicial

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube

variable {n : ℕ}

/-- `#{t ∈ T : t < k}`. -/
def cnt (T : Finset (Fin n)) (k : ℕ) : ℕ := (T.filter (fun t => t.val < k)).card

lemma cnt_le_card (T : Finset (Fin n)) (k : ℕ) : cnt T k ≤ T.card := Finset.card_filter_le _ _

lemma cnt_mono (T : Finset (Fin n)) : Monotone (cnt T) := fun a b h => by
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, lt_of_lt_of_le ht.2 h⟩

lemma cnt_zero (T : Finset (Fin n)) : cnt T 0 = 0 := by
  simp [cnt]

lemma cnt_n (T : Finset (Fin n)) : cnt T n = T.card := by
  unfold cnt
  rw [Finset.filter_true_of_mem fun t _ => t.2]

lemma cnt_succ (T : Finset (Fin n)) (t : Fin n) :
    cnt T (t.val + 1) = cnt T t.val + if t ∈ T then 1 else 0 := by
  unfold cnt
  have : T.filter (fun s => s.val < t.val + 1) =
      T.filter (fun s => s.val < t.val) ∪ T.filter (fun s => s = t) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hs, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, Fin.ext h⟩
    · rintro (⟨hs, h⟩ | ⟨hs, rfl⟩)
      · exact ⟨hs, by omega⟩
      · exact ⟨hs, by omega⟩
  rw [this, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [Finset.filter_eq' T t, ite_eq_left h, Finset.card_singleton]
    · rw [Finset.filter_eq' T t, ite_eq_right h, Finset.card_empty]
  · rw [Finset.disjoint_filter]
    rintro s - h rfl
    exact lt_irrefl _ h

lemma cnt_succ_le (T : Finset (Fin n)) (t : Fin n) : cnt T (t.val + 1) ≤ cnt T t.val + 1 := by
  rw [cnt_succ]; split_ifs <;> omega

/-- **`sig T : [n] → [|T|]`**, `j ↦ #{t ∈ T : t < j}`. -/
def sig (T : Finset (Fin n)) : ⦋n⦌ ⟶ ⦋T.card⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun j => ⟨cnt T j.val, Nat.lt_succ_of_le (cnt_le_card T _)⟩
      monotone' := fun _ _ h => cnt_mono T h }

@[simp] lemma sig_val (T : Finset (Fin n)) (j : Fin (n + 1)) :
    ((sig T).toOrderHom j).val = cnt T j.val := rfl

lemma exists_cnt_eq (T : Finset (Fin n)) :
    ∀ k ≤ n, ∀ i ≤ cnt T k, ∃ j ≤ k, cnt T j = i := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    rw [cnt_zero] at hi
    exact ⟨0, le_rfl, by rw [cnt_zero]; omega⟩
  | succ k ih =>
    intro hk i hi
    have h : cnt T (k + 1) ≤ cnt T k + 1 := cnt_succ_le T ⟨k, by omega⟩
    have hm : cnt T k ≤ cnt T (k + 1) := cnt_mono T (Nat.le_succ k)
    rcases Nat.lt_or_ge (cnt T k) i with h' | h'
    · exact ⟨k + 1, le_rfl, le_antisymm (h.trans (Nat.succ_le_of_lt h')) hi⟩
    · obtain ⟨j, hj, hj'⟩ := ih (by omega) i h'
      exact ⟨j, by omega, hj'⟩

instance epi_sig (T : Finset (Fin n)) : Epi (sig T) := by
  rw [SimplexCategory.epi_iff_surjective]
  intro i
  have hi : i.val ≤ cnt T n := by rw [cnt_n]; exact Nat.lt_succ_iff.1 i.2
  obtain ⟨j, hj, hj'⟩ := exists_cnt_eq T n le_rfl i.val hi
  exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, Fin.ext hj'⟩

/-! ### Surjections from step sets -/

variable {k : ℕ}

/-- The steps of `σ : [n] → [k]`. -/
def steps (σ : ⦋n⦌ ⟶ ⦋k⦌) : Finset (Fin n) :=
  Finset.univ.filter fun t => σ.toOrderHom t.castSucc < σ.toOrderHom t.succ

lemma surj_of_epi (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] : Function.Surjective σ.toOrderHom :=
  (SimplexCategory.epi_iff_surjective (f := σ)).1 inferInstance

lemma σ_zero (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] : (σ.toOrderHom 0).val = 0 := by
  obtain ⟨j, hj⟩ := surj_of_epi σ (0 : Fin (k + 1))
  have h1 := Fin.le_def.1 (σ.toOrderHom.monotone (Fin.zero_le j))
  rw [hj] at h1
  have h2 : (σ.toOrderHom 0).val ≤ 0 := h1
  omega

lemma σ_step_le (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] (t : Fin n) :
    (σ.toOrderHom t.succ).val ≤ (σ.toOrderHom t.castSucc).val + 1 := by
  by_contra h
  have h' : (σ.toOrderHom t.castSucc).val + 1 < (σ.toOrderHom t.succ).val := by omega
  have hlt : (σ.toOrderHom t.castSucc).val + 1 < k + 1 := by
    have h0 : (σ.toOrderHom t.succ).val < k + 1 := (σ.toOrderHom t.succ).2
    omega
  obtain ⟨j, hj⟩ := surj_of_epi σ (⟨(σ.toOrderHom t.castSucc).val + 1, hlt⟩ : Fin (k + 1))
  have hjv := congrArg Fin.val hj
  simp only at hjv
  rcases le_or_gt j t.castSucc with hj' | hj'
  · have := Fin.le_def.1 (σ.toOrderHom.monotone hj')
    omega
  · have hj'' : t.succ ≤ j := by
      rw [Fin.le_def]; rw [Fin.lt_def] at hj'; simp only [Fin.val_castSucc] at hj'
      simp only [Fin.val_succ]; omega
    have := Fin.le_def.1 (σ.toOrderHom.monotone hj'')
    omega

/-- **Every ordinal surjection is counted by its steps.** -/
lemma val_eq_cnt (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] :
    ∀ (j : ℕ) (hj : j < n + 1), (σ.toOrderHom ⟨j, hj⟩).val = cnt (steps σ) j := by
  intro j
  induction j with
  | zero => intro _; rw [cnt_zero]; exact σ_zero σ
  | succ j ih =>
    intro hj
    have h := cnt_succ (steps σ) ⟨j, by omega⟩
    have ih' := ih (by omega)
    have hle := σ_step_le σ ⟨j, by omega⟩
    have hmono := Fin.le_def.1 (σ.toOrderHom.monotone
      (show (Fin.castSucc ⟨j, by omega⟩ : Fin (n + 1)) ≤ Fin.succ ⟨j, by omega⟩ from
        Fin.le_def.2 (by simp)))
    have e1 : (Fin.castSucc (⟨j, by omega⟩ : Fin n) : Fin (n + 1)) = ⟨j, by omega⟩ := rfl
    have e2 : (Fin.succ (⟨j, by omega⟩ : Fin n) : Fin (n + 1)) = ⟨j + 1, hj⟩ := rfl
    rw [e1, e2] at hle hmono
    simp only at h
    rw [h, ← ih']
    split_ifs with hs
    · simp only [steps, Finset.mem_filter, Finset.mem_univ, true_and, e1, e2] at hs
      have := Fin.lt_def.1 hs
      omega
    · simp only [steps, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, e1, e2] at hs
      have := Fin.le_def.1 hs
      omega

lemma card_steps (σ : ⦋n⦌ ⟶ ⦋k⦌) [Epi σ] : (steps σ).card = k := by
  rw [← cnt_n, ← val_eq_cnt σ n (by omega)]
  obtain ⟨j, hj⟩ := surj_of_epi σ (Fin.last k)
  have h2 := Fin.le_def.1 (σ.toOrderHom.monotone (Fin.le_last j))
  rw [hj] at h2
  have h3 : (σ.toOrderHom (Fin.last n)).val < k + 1 := (σ.toOrderHom (Fin.last n)).2
  have h4 : (Fin.last k).val = k := rfl
  rw [h4] at h2
  change (σ.toOrderHom (Fin.last n)).val = k
  have h5 : j ≤ Fin.last n := Fin.le_last j
  have h6 := Fin.le_def.1 (σ.toOrderHom.monotone h5)
  rw [hj] at h6
  rw [h4] at h6
  omega

lemma steps_sig (T : Finset (Fin n)) : steps (sig T) = T := by
  ext t
  simp only [steps, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, sig_val,
    Fin.val_succ, Fin.val_castSucc]
  rw [cnt_succ]
  split_ifs with h <;> simp [h]

/-! ### Factorizations -/

lemma mem_of_fac {T T' : Finset (Fin n)} (ρ : ⦋T'.card⦌ ⟶ ⦋T.card⦌) (h : sig T' ≫ ρ = sig T)
    {t : Fin n} (ht : t ∈ T) : t ∈ T' := by
  by_contra ht'
  have h1 : (sig T').toOrderHom t.castSucc = (sig T').toOrderHom t.succ := by
    apply Fin.ext
    simp only [sig_val, Fin.val_castSucc, Fin.val_succ]
    rw [cnt_succ, ite_eq_right ht', Nat.add_zero]
  have h2 : (sig T).toOrderHom t.castSucc = (sig T).toOrderHom t.succ := by
    rw [← h]
    change ρ.toOrderHom ((sig T').toOrderHom t.castSucc) = ρ.toOrderHom ((sig T').toOrderHom t.succ)
    rw [h1]
  have h3 := congrArg Fin.val h2
  simp only [sig_val, Fin.val_castSucc, Fin.val_succ] at h3
  rw [cnt_succ, ite_eq_left ht] at h3
  omega

lemma le_of_fac {T T' : Finset (Fin n)} (ρ : ⦋T'.card⦌ ⟶ ⦋T.card⦌) (h : sig T' ≫ ρ = sig T) :
    T ≤ T' := fun _ ht => mem_of_fac ρ h ht

/-- `cnt T'` determines `cnt T` for `T ⊆ T'`. -/
lemma cnt_eq_of_le {T T' : Finset (Fin n)} (hT : T ≤ T') {a b : ℕ} (hab : a ≤ b)
    (h : cnt T' a = cnt T' b) : cnt T a = cnt T b := by
  have hsub : ∀ U : Finset (Fin n), U.filter (fun t => t.val < a) ⊆ U.filter (fun t => t.val < b) := by
    intro U t ht
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hab⟩
  have e' : T'.filter (fun t => t.val < a) = T'.filter (fun t => t.val < b) :=
    Finset.eq_of_subset_of_card_le (hsub T') (le_of_eq h.symm)
  apply le_antisymm (Finset.card_le_card (hsub T))
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  refine ⟨ht.1, ?_⟩
  have : t ∈ T'.filter (fun t => t.val < b) := Finset.mem_filter.2 ⟨hT ht.1, ht.2⟩
  rw [← e'] at this
  exact (Finset.mem_filter.1 this).2

/-- A chosen section of `sig T'`. -/
noncomputable def sec (T : Finset (Fin n)) : ⦋T.card⦌ ⟶ ⦋n⦌ :=
  (isSplitEpi_of_epi (sig T)).exists_splitEpi.some.section_

lemma sec_sig (T : Finset (Fin n)) : sec T ≫ sig T = 𝟙 _ :=
  (isSplitEpi_of_epi (sig T)).exists_splitEpi.some.id

/-- **The cube arrow** `ρ : [|T'|] → [|T|]` for `T ⊆ T'`, with `sig T' ≫ ρ = sig T`. -/
noncomputable def rho (T T' : Finset (Fin n)) : ⦋T'.card⦌ ⟶ ⦋T.card⦌ := sec T' ≫ sig T

lemma sig_rho {T T' : Finset (Fin n)} (hT : T ≤ T') : sig T' ≫ rho T T' = sig T := by
  ext j : 3
  change (sig T).toOrderHom ((sec T').toOrderHom ((sig T').toOrderHom j)) = (sig T).toOrderHom j
  set j' := (sec T').toOrderHom ((sig T').toOrderHom j)
  have hj' : (sig T').toOrderHom j' = (sig T').toOrderHom j := by
    change ((sec T' ≫ sig T').toOrderHom) ((sig T').toOrderHom j) = _
    rw [sec_sig]; rfl
  have hv := congrArg Fin.val hj'
  simp only [sig_val] at hv
  apply Fin.ext
  simp only [sig_val]
  rcases le_total j'.val j.val with h | h
  · exact cnt_eq_of_le hT h hv
  · exact (cnt_eq_of_le hT h hv.symm).symm

lemma rho_unique {T T' : Finset (Fin n)} (hT : T ≤ T') (ρ : ⦋T'.card⦌ ⟶ ⦋T.card⦌)
    (h : sig T' ≫ ρ = sig T) : ρ = rho T T' := by
  rw [← cancel_epi (sig T'), h, sig_rho hT]

theorem epi_rho {T T' : Finset (Fin n)} (hT : T ≤ T') : Epi (rho T T') := by
  have : Epi (sig T' ≫ rho T T') := by rw [sig_rho hT]; infer_instance
  exact epi_of_epi (sig T') _

lemma rho_id (T : Finset (Fin n)) : rho T T = 𝟙 _ :=
  (rho_unique le_rfl (𝟙 _) (Category.comp_id _)).symm

lemma rho_comp {T T' T'' : Finset (Fin n)} (h : T ≤ T') (h' : T' ≤ T'') :
    rho T' T'' ≫ rho T T' = rho T T'' :=
  rho_unique (h.trans h') _ (by rw [← Category.assoc, sig_rho h', sig_rho h])

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube
