module

public import StableAdams.CategoryTheory.Monoidal.Permutative.SeparatingShuffle
public import Mathlib.Data.Finset.Sort
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Inverses, sorted subsets, the standard May object and conjugation

In a strict permutative category `𝒜`:

* `invM f` is a chosen inverse of an invertible arrow, with its total-composition laws;
* `sl A` is the increasing list of a subset `A ⊆ Fin n`; filtering it gives the sorted list of the
  filtered subset;
* for singleton objects `x_t`, the standard May object `std x` has `a_A = ⊗_{t ∈ A} x_t` in
  increasing order and comparison arrows the block shuffles `P_{A,C}`;
* a May object `W` conjugated by isomorphisms `e_A : W_A ⟶ a_A` with `e_∅ = 1` is the May object
  with comparisons `e_{A∪C}⁻¹ i^W_{A,C} (e_A ⊗ e_C)`;
* a May arrow with invertible components has an inverse May arrow.
-/

universe u

open Classical

namespace StableAdams.AlgebraicPermutativeCategories

namespace StrictPermCat

variable {𝒜 : StrictPermCat.{u}}

variable (𝒜) in
/-- A chosen inverse of an invertible arrow (the arrow itself otherwise). -/
noncomputable def invM (f : 𝒜.Mor) : 𝒜.Mor := if h : 𝒜.IsIsoMor f then h.choose else f

section iso

variable {f g : 𝒜.Mor}

lemma invM_spec (hf : 𝒜.IsIsoMor f) : 𝒜.tgt f = 𝒜.src (𝒜.invM f) ∧ 𝒜.tgt (𝒜.invM f) = 𝒜.src f ∧
    𝒜.cmp f (𝒜.invM f) = 𝒜.ident (𝒜.src f) ∧ 𝒜.cmp (𝒜.invM f) f = 𝒜.ident (𝒜.tgt f) := by
  have e : 𝒜.invM f = hf.choose := dite_eq_left_of_eq_true (eq_true hf)
  obtain ⟨h₁, h₂, k₁, k₂⟩ := hf.choose_spec
  rw [e]
  exact ⟨h₁, h₂, by rw [cmp_eq h₁, k₁], by rw [cmp_eq h₂, k₂]; exact congrArg _ h₁.symm⟩

lemma src_invM (hf : 𝒜.IsIsoMor f) : 𝒜.src (𝒜.invM f) = 𝒜.tgt f := (invM_spec hf).1.symm

lemma tgt_invM (hf : 𝒜.IsIsoMor f) : 𝒜.tgt (𝒜.invM f) = 𝒜.src f := (invM_spec hf).2.1

lemma cmp_invM (hf : 𝒜.IsIsoMor f) : 𝒜.cmp f (𝒜.invM f) = 𝒜.ident (𝒜.src f) := (invM_spec hf).2.2.1

lemma invM_cmp (hf : 𝒜.IsIsoMor f) : 𝒜.cmp (𝒜.invM f) f = 𝒜.ident (𝒜.tgt f) := (invM_spec hf).2.2.2

lemma isIso_of_cmp (h₁ : 𝒜.tgt f = 𝒜.src g) (h₂ : 𝒜.tgt g = 𝒜.src f) (k₁ : 𝒜.cmp f g = 𝒜.ident (𝒜.src f))
    (k₂ : 𝒜.cmp g f = 𝒜.ident (𝒜.src g)) : 𝒜.IsIsoMor f :=
  ⟨g, h₁, h₂, by rw [← cmp_eq h₁]; exact k₁, by rw [← cmp_eq h₂]; exact k₂⟩

lemma isIso_invM (hf : 𝒜.IsIsoMor f) : 𝒜.IsIsoMor (𝒜.invM f) :=
  isIso_of_cmp (tgt_invM hf) (src_invM hf).symm (by rw [invM_cmp hf, src_invM hf]) (cmp_invM hf)

/-- An arrow which is a right inverse of an invertible arrow is its chosen inverse. -/
lemma invM_unique (hf : 𝒜.IsIsoMor f) (h : 𝒜.tgt f = 𝒜.src g) (k : 𝒜.cmp f g = 𝒜.ident (𝒜.src f)) :
    𝒜.invM f = g := by
  calc 𝒜.invM f = 𝒜.cmp (𝒜.invM f) (𝒜.ident (𝒜.src f)) := (cmp_ident _ (tgt_invM hf).symm).symm
    _ = 𝒜.cmp (𝒜.cmp (𝒜.invM f) f) g := by rw [← k, cmp_assoc (tgt_invM hf) h]
    _ = g := by rw [invM_cmp hf, ident_cmp _ h]

lemma invM_invM (hf : 𝒜.IsIsoMor f) : 𝒜.invM (𝒜.invM f) = f :=
  invM_unique (isIso_invM hf) (tgt_invM hf) (by rw [invM_cmp hf, src_invM hf])

lemma isIso_ident (a : 𝒜.Ob) : 𝒜.IsIsoMor (𝒜.ident a) :=
  isIso_of_cmp (by rw [𝒜.tgt_ident, 𝒜.src_ident]) (by rw [𝒜.tgt_ident, 𝒜.src_ident])
    (by rw [cmp_ident_ident, 𝒜.src_ident]) (by rw [cmp_ident_ident, 𝒜.src_ident])

@[simp] lemma invM_ident (a : 𝒜.Ob) : 𝒜.invM (𝒜.ident a) = 𝒜.ident a :=
  invM_unique (isIso_ident a) (by rw [𝒜.tgt_ident, 𝒜.src_ident]) (by rw [cmp_ident_ident, 𝒜.src_ident])

lemma isIso_cmp (hf : 𝒜.IsIsoMor f) (hg : 𝒜.IsIsoMor g) (h : 𝒜.tgt f = 𝒜.src g) :
    𝒜.IsIsoMor (𝒜.cmp f g) ∧ 𝒜.invM (𝒜.cmp f g) = 𝒜.cmp (𝒜.invM g) (𝒜.invM f) := by
  have c₁ : 𝒜.tgt (𝒜.invM g) = 𝒜.src (𝒜.invM f) := by rw [tgt_invM hg, src_invM hf, h]
  have c₂ : 𝒜.tgt g = 𝒜.src (𝒜.cmp (𝒜.invM g) (𝒜.invM f)) := by rw [src_cmp c₁, src_invM hg]
  have h₁ : 𝒜.tgt (𝒜.cmp f g) = 𝒜.src (𝒜.cmp (𝒜.invM g) (𝒜.invM f)) := by rw [tgt_cmp h, c₂]
  have k₁ : 𝒜.cmp (𝒜.cmp f g) (𝒜.cmp (𝒜.invM g) (𝒜.invM f)) = 𝒜.ident (𝒜.src (𝒜.cmp f g)) := by
    rw [cmp_assoc h c₂, ← cmp_assoc (src_invM hg).symm c₁, cmp_invM hg,
      ident_cmp _ (by rw [src_invM hf, h]), cmp_invM hf, src_cmp h]
  have hiso : 𝒜.IsIsoMor (𝒜.cmp f g) := by
    refine isIso_of_cmp h₁ ?_ k₁ ?_
    · rw [tgt_cmp c₁, tgt_invM hf, src_cmp h]
    · rw [cmp_assoc c₁ (by rw [tgt_invM hf, src_cmp h]),
        ← cmp_assoc (tgt_invM hf) h, invM_cmp hf, ident_cmp _ h, invM_cmp hg,
        src_cmp c₁, src_invM hg]
  exact ⟨hiso, invM_unique hiso h₁ k₁⟩

lemma isIso_tensor (hf : 𝒜.IsIsoMor f) (hg : 𝒜.IsIsoMor g) :
    𝒜.IsIsoMor (𝒜.tensorMor f g) ∧ 𝒜.invM (𝒜.tensorMor f g) = 𝒜.tensorMor (𝒜.invM f) (𝒜.invM g) := by
  have h₁ : 𝒜.tgt (𝒜.tensorMor f g) = 𝒜.src (𝒜.tensorMor (𝒜.invM f) (𝒜.invM g)) := by
    rw [𝒜.tgt_tensor, 𝒜.src_tensor, src_invM hf, src_invM hg]
  have k₁ : 𝒜.cmp (𝒜.tensorMor f g) (𝒜.tensorMor (𝒜.invM f) (𝒜.invM g)) =
      𝒜.ident (𝒜.src (𝒜.tensorMor f g)) := by
    rw [← tensor_cmp (src_invM hf).symm (src_invM hg).symm, cmp_invM hf, cmp_invM hg, tensor_ident_ident,
      𝒜.src_tensor]
  have hiso : 𝒜.IsIsoMor (𝒜.tensorMor f g) := by
    refine isIso_of_cmp h₁ (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, tgt_invM hf, tgt_invM hg]) k₁ ?_
    rw [← tensor_cmp (tgt_invM hf) (tgt_invM hg), invM_cmp hf, invM_cmp hg, tensor_ident_ident,
      𝒜.src_tensor, src_invM hf, src_invM hg]
  exact ⟨hiso, invM_unique hiso h₁ k₁⟩

lemma isIso_sym (a b : 𝒜.Ob) : 𝒜.IsIsoMor (𝒜.sym a b) :=
  isIso_of_cmp (g := 𝒜.sym b a) (by rw [𝒜.tgt_sym, 𝒜.src_sym]) (by rw [𝒜.tgt_sym, 𝒜.src_sym])
    (by rw [sym_sym', 𝒜.src_sym]) (by rw [sym_sym', 𝒜.src_sym])

lemma isIso_sh {n : ℕ} (x : Fin n → 𝒜.Ob) (p : Fin n → Bool) : ∀ L : List (Fin n), 𝒜.IsIsoMor (sh x p L)
  | [] => isIso_ident _
  | t :: L => by
    by_cases h : p t = true
    · rw [sh_cons_pos x p L h]; exact (isIso_tensor (isIso_ident _) (isIso_sh x p L)).1
    · rw [sh_cons_neg x p L (by simpa using h)]
      refine (isIso_cmp (isIso_tensor (isIso_ident _) (isIso_sh x p L)).1
        (isIso_tensor (isIso_sym _ _) (isIso_ident _)).1 ?_).1
      rw [𝒜.tgt_tensor, 𝒜.tgt_ident, tgt_sh, 𝒜.src_tensor, 𝒜.src_sym, 𝒜.src_ident, 𝒜.tensorOb_assoc]

/-- Cancelling an invertible arrow on the left. -/
lemma invM_cancel (hf : 𝒜.IsIsoMor f) {k : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src k) :
    𝒜.cmp (𝒜.invM f) (𝒜.cmp f k) = k := by
  rw [← cmp_assoc (tgt_invM hf) h, invM_cmp hf, ident_cmp _ h]

/-- Cancelling an invertible arrow on the right. -/
lemma cancel_invM (hf : 𝒜.IsIsoMor f) {k : 𝒜.Mor} (h : 𝒜.tgt k = 𝒜.src f) :
    𝒜.cmp (𝒜.cmp k f) (𝒜.invM f) = k := by
  rw [cmp_assoc h (src_invM hf).symm, cmp_invM hf, cmp_ident _ h.symm]

end iso

end StrictPermCat

/-! ### Sorted subsets -/

/-- The increasing list of a subset. -/
noncomputable def sl {n : ℕ} (A : Finset (Fin n)) : List (Fin n) := A.sort (· ≤ ·)

variable {n : ℕ}

lemma sl_nodup (A : Finset (Fin n)) : (sl A).Nodup := Finset.sort_nodup _ _

lemma sl_toFinset (A : Finset (Fin n)) : (sl A).toFinset = A := Finset.sort_toFinset _ _

lemma mem_sl {A : Finset (Fin n)} {t : Fin n} : t ∈ sl A ↔ t ∈ A := Finset.mem_sort _

@[simp] lemma sl_empty : sl (∅ : Finset (Fin n)) = [] := Finset.sort_empty _

@[simp] lemma sl_singleton (t : Fin n) : sl {t} = [t] := Finset.sort_singleton _ _

/-- Filtering the increasing list of a subset gives the increasing list of the filtered subset. -/
lemma sl_filter (A : Finset (Fin n)) (q : Fin n → Bool) :
    (sl A).filter q = sl (A.filter fun u => q u = true) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((Finset.pairwise_sort _ _).filter q)
    (Finset.pairwise_sort _ _)
  apply List.perm_of_nodup_nodup_toFinset_eq ((sl_nodup A).filter q) (sl_nodup _)
  rw [List.toFinset_filter, sl_toFinset, sl_toFinset]

lemma sl_filter_eq {A B : Finset (Fin n)} (q : Fin n → Bool) (h : ∀ u, (u ∈ A ∧ q u = true) ↔ u ∈ B) :
    (sl A).filter q = sl B := by
  rw [sl_filter]; congr 1; ext u; rw [Finset.mem_filter]; exact h u

/-- A strictly increasing list is the increasing list of its underlying subset. -/
lemma sl_of_pairwise {L : List (Fin n)} (h : L.Pairwise (· < ·)) : sl L.toFinset = L := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) (h.imp le_of_lt)
  exact List.perm_of_nodup_nodup_toFinset_eq (sl_nodup _) (h.imp fun hab => ne_of_lt hab) (sl_toFinset _)

lemma pairwise_sl (A : Finset (Fin n)) : (sl A).Pairwise (· < ·) :=
  ((Finset.pairwise_sort A (· ≤ ·)).and (sl_nodup A)).imp fun ⟨h₁, h₂⟩ => lt_of_le_of_ne h₁ h₂

/-- The membership predicate of a subset. -/
abbrev mp (S : Finset (Fin n)) : Fin n → Bool := fun u => decide (u ∈ S)

lemma filter_mp_left {S T : Finset (Fin n)} : (sl (S ∪ T)).filter (mp S) = sl S :=
  sl_filter_eq _ fun u => by simp only [mp, Finset.mem_union, decide_eq_true_eq]; tauto

lemma filter_mp_right {S T : Finset (Fin n)} (h : Disjoint S T) :
    (sl (S ∪ T)).filter (fun u => !mp S u) = sl T :=
  sl_filter_eq _ fun u => by
    have : u ∈ S → u ∉ T := fun hu => Finset.disjoint_left.mp h hu
    simp only [mp, Finset.mem_union, Bool.not_eq_true', decide_eq_false_iff_not]; tauto

open StrictPermCat

variable {𝒜 : StrictPermCat.{u}}

/-! ### The standard May object -/

/-- The standard May object: ordered tensors of the singleton objects, with the block shuffles as
comparisons. -/
noncomputable def std (x : Fin n → 𝒜.Ob) : MayOb 𝒜 n where
  a A := wT x (sl A)
  i S T _ := sh x (mp S) (sl (S ∪ T))
  src_i _ _ _ := src_sh _ _ _
  tgt_i S T h := by rw [tgt_sh, filter_mp_left, filter_mp_right h]
  a_empty := by rw [sl_empty]; rfl
  i_empty_left T := by
    rw [sh_none x (fun u _ => by simp), Finset.empty_union]
  i_empty_right S := by
    rw [sh_all x (fun u hu => by simpa [mem_sl] using hu), Finset.union_empty]
  iso_i _ _ _ := isIso_sh _ _ _
  coh R S T hRS hRT hST := by
    rw [← cmp_eq, ← cmp_eq]
    have dRS := Finset.disjoint_left.mp hRS
    have dRT := Finset.disjoint_left.mp hRT
    have dST := Finset.disjoint_left.mp hST
    have e1 : sh x (mp (R ∪ S)) (sl (R ∪ S ∪ T)) = sh x (fun u => mp R u || mp S u) (sl (R ∪ S ∪ T)) :=
      sh_congr x fun u _ => by simp only [mp, Finset.mem_union, Bool.decide_or]
    have f1 : (sl (R ∪ S ∪ T)).filter (fun u => mp R u || mp S u) = sl (R ∪ S) :=
      sl_filter_eq _ fun u => by simp only [mp, Finset.mem_union, Bool.or_eq_true, decide_eq_true_eq]; tauto
    have f2 : (sl (R ∪ S ∪ T)).filter (fun u => !(mp R u || mp S u)) = sl T :=
      sl_filter_eq _ fun u => by
        have := @dRT u; have := @dST u
        simp only [mp, Finset.mem_union, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        tauto
    have f3 : (sl (R ∪ S ∪ T)).filter (mp R) = sl R :=
      sl_filter_eq _ fun u => by simp only [mp, Finset.mem_union, decide_eq_true_eq]; tauto
    have f4 : (sl (R ∪ S ∪ T)).filter (fun u => !mp R u) = sl (S ∪ T) :=
      sl_filter_eq _ fun u => by
        have := @dRS u; have := @dRT u
        simp only [mp, Finset.mem_union, Bool.not_eq_true', decide_eq_false_iff_not]; tauto
    have := sh_assoc x (mp R) (mp S) (sl (R ∪ S ∪ T))
    rw [← e1, f1, f2, f3, f4] at this
    rw [this, Finset.union_assoc]
  symm_i S T h := by
    rw [← cmp_eq]
    have := sh_sym x (mp S) (sl (S ∪ T))
    rw [filter_mp_left, filter_mp_right h] at this
    rw [this, Finset.union_comm T S]
    refine sh_congr x fun u hu => ?_
    have : u ∈ S → u ∉ T := fun hu => Finset.disjoint_left.mp h hu
    rw [mem_sl, Finset.mem_union] at hu
    by_cases hS : u ∈ S <;> simp [mp, hS] <;> tauto

@[simp] lemma std_a (x : Fin n → 𝒜.Ob) (A : Finset (Fin n)) : (std x).a A = wT x (sl A) := rfl

lemma std_i (x : Fin n → 𝒜.Ob) (S T : Finset (Fin n)) (h : Disjoint S T) :
    (std x).i S T h = sh x (mp S) (sl (S ∪ T)) := rfl

/-! ### Conjugation of a May object by isomorphisms -/

section conj

variable (W : MayOb 𝒜 n) (e : Finset (Fin n) → 𝒜.Mor)

/-- The conjugated comparison `e_{S∪T}⁻¹ i^W_{S,T} (e_S ⊗ e_T)`. -/
noncomputable def conjI (S T : Finset (Fin n)) (h : Disjoint S T) : 𝒜.Mor :=
  𝒜.cmp (𝒜.cmp (𝒜.invM (e (S ∪ T))) (W.i S T h)) (𝒜.tensorMor (e S) (e T))

variable {W e} (hs : ∀ A, 𝒜.src (e A) = W.a A) (hi : ∀ A, 𝒜.IsIsoMor (e A))
include hs hi

lemma conjI_c1 (S T : Finset (Fin n)) (h : Disjoint S T) :
    𝒜.tgt (𝒜.invM (e (S ∪ T))) = 𝒜.src (W.i S T h) := by rw [tgt_invM (hi _), hs, W.src_i]

lemma conjI_c2 (S T : Finset (Fin n)) (h : Disjoint S T) :
    𝒜.tgt (𝒜.cmp (𝒜.invM (e (S ∪ T))) (W.i S T h)) = 𝒜.src (𝒜.tensorMor (e S) (e T)) := by
  rw [tgt_cmp (conjI_c1 hs hi S T h), W.tgt_i, 𝒜.src_tensor, hs, hs]

lemma src_conjI (S T : Finset (Fin n)) (h : Disjoint S T) : 𝒜.src (conjI W e S T h) = 𝒜.tgt (e (S ∪ T)) := by
  rw [conjI, src_cmp (conjI_c2 hs hi S T h), src_cmp (conjI_c1 hs hi S T h), src_invM (hi _)]

lemma tgt_conjI (S T : Finset (Fin n)) (h : Disjoint S T) :
    𝒜.tgt (conjI W e S T h) = 𝒜.tensorOb (𝒜.tgt (e S)) (𝒜.tgt (e T)) := by
  rw [conjI, tgt_cmp (conjI_c2 hs hi S T h), 𝒜.tgt_tensor]

lemma isIso_conjI (S T : Finset (Fin n)) (h : Disjoint S T) : 𝒜.IsIsoMor (conjI W e S T h) :=
  (isIso_cmp (isIso_cmp (isIso_invM (hi _)) (W.iso_i S T h) (conjI_c1 hs hi S T h)).1
    (isIso_tensor (hi S) (hi T)).1 (conjI_c2 hs hi S T h)).1

lemma cmp_conjI (S T : Finset (Fin n)) (h : Disjoint S T) :
    𝒜.cmp (e (S ∪ T)) (conjI W e S T h) = 𝒜.cmp (W.i S T h) (𝒜.tensorMor (e S) (e T)) := by
  rw [conjI, ← cmp_assoc (by rw [src_cmp (conjI_c1 hs hi S T h), src_invM (hi _)]) (conjI_c2 hs hi S T h),
    ← cmp_assoc (src_invM (hi _)).symm (conjI_c1 hs hi S T h), cmp_invM (hi _),
    ident_cmp _ (by rw [hs, W.src_i])]

lemma conj_left (R S T : Finset (Fin n)) (hRS : Disjoint R S) :
    𝒜.cmp (𝒜.tensorMor (e (R ∪ S)) (e T)) (𝒜.tensorMor (conjI W e R S hRS) (𝒜.ident (𝒜.tgt (e T)))) =
      𝒜.cmp (𝒜.tensorMor (W.i R S hRS) (𝒜.ident (W.a T))) (𝒜.tensorMor (𝒜.tensorMor (e R) (e S)) (e T)) := by
  rw [← tensor_cmp (src_conjI hs hi R S hRS).symm (𝒜.src_ident _).symm,
    ← tensor_cmp (by rw [W.tgt_i, 𝒜.src_tensor, hs, hs]) (by rw [𝒜.tgt_ident, hs]),
    cmp_ident _ rfl, ident_cmp _ (hs T).symm, cmp_conjI hs hi]

lemma conj_right (R S T : Finset (Fin n)) (hST : Disjoint S T) :
    𝒜.cmp (𝒜.tensorMor (e R) (e (S ∪ T))) (𝒜.tensorMor (𝒜.ident (𝒜.tgt (e R))) (conjI W e S T hST)) =
      𝒜.cmp (𝒜.tensorMor (𝒜.ident (W.a R)) (W.i S T hST)) (𝒜.tensorMor (e R) (𝒜.tensorMor (e S) (e T))) := by
  rw [← tensor_cmp (𝒜.src_ident _).symm (src_conjI hs hi S T hST).symm,
    ← tensor_cmp (by rw [𝒜.tgt_ident, hs]) (by rw [W.tgt_i, 𝒜.src_tensor, hs, hs]),
    cmp_ident _ rfl, ident_cmp _ (hs R).symm, cmp_conjI hs hi]

variable (he : e ∅ = 𝒜.ident 𝒜.unit)
include he

/-- A May object conjugated by isomorphisms `e_A : W_A ⟶ a_A` with `e_∅ = 1`. -/
noncomputable def conj : MayOb 𝒜 n where
  a A := 𝒜.tgt (e A)
  i := conjI W e
  src_i := src_conjI hs hi
  tgt_i := tgt_conjI hs hi
  a_empty := by rw [he, 𝒜.tgt_ident]
  i_empty_left T := by
    rw [conjI, W.i_empty_left, he, 𝒜.unit_tensorMor, Finset.empty_union,
      cmp_ident _ (by rw [tgt_invM (hi _), hs]), invM_cmp (hi _)]
  i_empty_right S := by
    rw [conjI, W.i_empty_right, he, 𝒜.tensorMor_unit, Finset.union_empty,
      cmp_ident _ (by rw [tgt_invM (hi _), hs]), invM_cmp (hi _)]
  iso_i := isIso_conjI hs hi
  coh R S T hRS hRT hST := by
    rw [← cmp_eq, ← cmp_eq]
    have hRST := Finset.disjoint_union_left.mpr ⟨hRT, hST⟩
    have hRST' := Finset.disjoint_union_right.mpr ⟨hRS, hRT⟩
    have L := conj_left hs hi R S T hRS
    have R' := conj_right hs hi R S T hST
    have wc := W.coh R S T hRS hRT hST
    rw [← cmp_eq, ← cmp_eq] at wc
    calc 𝒜.cmp (conjI W e (R ∪ S) T hRST) (𝒜.tensorMor (conjI W e R S hRS) (𝒜.ident (𝒜.tgt (e T))))
        = 𝒜.cmp (𝒜.cmp (𝒜.invM (e (R ∪ S ∪ T))) (W.i (R ∪ S) T hRST))
            (𝒜.cmp (𝒜.tensorMor (e (R ∪ S)) (e T))
              (𝒜.tensorMor (conjI W e R S hRS) (𝒜.ident (𝒜.tgt (e T))))) := by
          rw [conjI, cmp_assoc (conjI_c2 hs hi _ _ hRST)
            (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, src_conjI hs hi, 𝒜.src_ident])]
      _ = 𝒜.cmp (𝒜.cmp (𝒜.cmp (𝒜.invM (e (R ∪ S ∪ T))) (W.i (R ∪ S) T hRST))
              (𝒜.tensorMor (W.i R S hRS) (𝒜.ident (W.a T))))
            (𝒜.tensorMor (𝒜.tensorMor (e R) (e S)) (e T)) := by
          rw [L, ← cmp_assoc (by rw [tgt_cmp (conjI_c1 hs hi _ _ hRST), W.tgt_i, 𝒜.src_tensor,
            W.src_i, 𝒜.src_ident]) (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, 𝒜.src_tensor, W.tgt_i,
              𝒜.tgt_ident, hs, hs, hs])]
      _ = 𝒜.cmp (𝒜.cmp (𝒜.invM (e (R ∪ (S ∪ T))))
              (𝒜.cmp (W.i R (S ∪ T) hRST') (𝒜.tensorMor (𝒜.ident (W.a R)) (W.i S T hST))))
            (𝒜.tensorMor (e R) (𝒜.tensorMor (e S) (e T))) := by
          rw [cmp_assoc (conjI_c1 hs hi _ _ hRST) (by rw [W.tgt_i, 𝒜.src_tensor, W.src_i, 𝒜.src_ident]),
            wc, Finset.union_assoc, 𝒜.tensorMor_assoc]
      _ = 𝒜.cmp (conjI W e R (S ∪ T) hRST') (𝒜.tensorMor (𝒜.ident (𝒜.tgt (e R))) (conjI W e S T hST)) := by
          rw [← cmp_assoc (conjI_c1 hs hi _ _ hRST') (by rw [W.tgt_i, 𝒜.src_tensor, W.src_i, 𝒜.src_ident]),
            cmp_assoc (by rw [tgt_cmp (conjI_c1 hs hi _ _ hRST'), W.tgt_i, 𝒜.src_tensor, W.src_i, 𝒜.src_ident])
              (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, 𝒜.src_tensor, W.tgt_i, 𝒜.tgt_ident, hs, hs, hs]),
            ← R', ← cmp_assoc (conjI_c2 hs hi _ _ hRST')
              (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, src_conjI hs hi, 𝒜.src_ident])]
          rfl
  symm_i S T h := by
    rw [← cmp_eq]
    have ws := W.symm_i S T h
    rw [← cmp_eq] at ws
    have nat := sym_natural' (e S) (e T)
    rw [hs, hs] at nat
    show 𝒜.cmp (conjI W e S T h) (𝒜.sym (𝒜.tgt (e S)) (𝒜.tgt (e T))) = conjI W e T S h.symm
    rw [conjI, cmp_assoc (conjI_c2 hs hi S T h) (by rw [𝒜.tgt_tensor, 𝒜.src_sym]), nat,
      ← cmp_assoc (by rw [tgt_cmp (conjI_c1 hs hi S T h), W.tgt_i, 𝒜.src_sym]) (by rw [𝒜.tgt_sym, 𝒜.src_tensor, hs, hs]),
      cmp_assoc (conjI_c1 hs hi S T h) (by rw [W.tgt_i, 𝒜.src_sym]), ws, conjI, Finset.union_comm]

@[simp] lemma conj_a (A : Finset (Fin n)) : (conj hs hi he).a A = 𝒜.tgt (e A) := rfl

lemma conj_i (S T : Finset (Fin n)) (h : Disjoint S T) : (conj hs hi he).i S T h = conjI W e S T h := rfl

end conj

/-! ### Inverse May arrows -/

namespace MayHom

variable {a b : MayOb 𝒜 n}

/-- The inverse of a May arrow with invertible components. -/
noncomputable def invH (f : MayHom a b) (hf : ∀ S, 𝒜.IsIsoMor (f.α S)) : MayHom b a where
  α S := 𝒜.invM (f.α S)
  src_α S := by rw [src_invM (hf S), f.tgt_α]
  tgt_α S := by rw [tgt_invM (hf S), f.src_α]
  α_empty := by rw [f.α_empty, invM_ident]
  nat S T h := by
    rw [← cmp_eq, ← cmp_eq]
    have fn := f.nat S T h
    rw [← cmp_eq, ← cmp_eq] at fn
    obtain ⟨hX, hX'⟩ := isIso_tensor (hf S) (hf T)
    have c1 : 𝒜.tgt (a.i S T h) = 𝒜.src (𝒜.tensorMor (f.α S) (f.α T)) := by
      rw [a.tgt_i, 𝒜.src_tensor, f.src_α, f.src_α]
    have c2 : 𝒜.tgt (f.α (S ∪ T)) = 𝒜.src (b.i S T h) := by rw [f.tgt_α, b.src_i]
    rw [← hX']
    calc 𝒜.cmp (b.i S T h) (𝒜.invM (𝒜.tensorMor (f.α S) (f.α T)))
        = 𝒜.cmp (𝒜.cmp (𝒜.invM (f.α (S ∪ T))) (𝒜.cmp (f.α (S ∪ T)) (b.i S T h)))
            (𝒜.invM (𝒜.tensorMor (f.α S) (f.α T))) := by rw [invM_cancel (hf _) c2]
      _ = 𝒜.cmp (𝒜.invM (f.α (S ∪ T))) (𝒜.cmp (𝒜.cmp (a.i S T h) (𝒜.tensorMor (f.α S) (f.α T)))
            (𝒜.invM (𝒜.tensorMor (f.α S) (f.α T)))) := by
          rw [← fn, cmp_assoc (by rw [tgt_invM (hf _), src_cmp c1, a.src_i, f.src_α])
            (by rw [tgt_cmp c1, src_invM hX])]
      _ = 𝒜.cmp (𝒜.invM (f.α (S ∪ T))) (a.i S T h) := by rw [cancel_invM hX c1]

@[simp] lemma invH_α (f : MayHom a b) (hf : ∀ S, 𝒜.IsIsoMor (f.α S)) (S : Finset (Fin n)) :
    (f.invH hf).α S = 𝒜.invM (f.α S) := rfl

end MayHom

end StableAdams.AlgebraicPermutativeCategories
