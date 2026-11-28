module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Maps
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlankedWordNormalForm
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertex sets of normal forms in necklaces

For a word `w` of beads in a necklace `T = neck S`, `VsA w i ⊆ [N]` is the union of the images of
the `i`-th flag sets of its beads.

* `normB_push_mono`: the normal form of a flagged simplex commutes with pushing along a
  monomorphism (any flag);
* **`vs_normB`**: for an injective simplex `σ` of a necklace, the vertex sets of the normal form of
  `(σ, F)` together with the first vertex are the images `σ(F_i)`;
* `VsA_append`, `VsA_push`: vertex sets of concatenations and of pushforwards.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

variable {q : ℕ}

/-! ### Normal forms commute with monomorphisms -/

/-- **The normal form commutes with monomorphisms**, for every flag. -/
theorem normB_push_mono {X Y : SSet.{u}} (g : X ⟶ Y) [Mono g] :
    ∀ (n : ℕ) (σ : X _⦋n⦌) (F : Fl n q), normB n (g.app _ σ) F = (normB n σ F).map (NB.push g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ F
  by_cases hU : F.top = Finset.univ
  · by_cases hJ : F.intJ.Nonempty
    · rw [normB_J _ F hU hJ, normB_J σ F hU hJ, List.map_append,
        ← NatTrans.naturality_apply g, ← NatTrans.naturality_apply g,
        ih _ (by have := F.jn_spec hJ; omega), ih _ (by have := F.jn_spec hJ; omega)]
    · rw [normB_ez _ F hU hJ, normB_ez σ F hU hJ]
      exact ezB_push_mono g σ F
  · rw [normB_ne _ F hU, normB_ne σ F hU, ← NatTrans.naturality_apply g]
    refine ih _ ?_ _ _
    have h1 : F.top.card < (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := F.top_ne.card_pos
    omega

/-! ### Vertex sets -/

variable {S : NShape}

/-- The positions of the `i`-th flag set of a bead. -/
noncomputable def bv (b : NB (neck.{u} S) q) (i : Fin (q + 1)) : Finset (Fin (S.N + 1)) :=
  (b.F.S i).image b.τ.g.toOrderHom

/-- **The vertex sets of a word.** -/
noncomputable def VsA (w : List (NB (neck.{u} S) q)) (i : Fin (q + 1)) : Finset (Fin (S.N + 1)) :=
  match w with
  | [] => ∅
  | b :: w => bv b i ∪ VsA w i

lemma VsA_nil (i : Fin (q + 1)) : VsA ([] : List (NB (neck.{u} S) q)) i = ∅ := rfl

lemma VsA_cons (b : NB (neck.{u} S) q) (w : List (NB (neck.{u} S) q)) (i : Fin (q + 1)) :
    VsA (b :: w) i = bv b i ∪ VsA w i := rfl

lemma VsA_append (w w' : List (NB (neck.{u} S) q)) (i : Fin (q + 1)) :
    VsA (w ++ w') i = VsA w i ∪ VsA w' i := by
  induction w with
  | nil => exact (Finset.empty_union _).symm
  | cons b w ih => rw [List.cons_append, VsA_cons, VsA_cons, ih, Finset.union_assoc]

lemma bv_push {S' : NShape} (f : neck.{u} S' ⟶ neck.{u} S) (b : NB (neck.{u} S') q) (i : Fin (q + 1)) :
    bv (NB.push f b) i = (bv b i).image (vf f) := by
  unfold bv
  rw [Finset.image_image]
  congr 1
  funext t
  exact app_g_vf f b.τ t

lemma VsA_push {S' : NShape} (f : neck.{u} S' ⟶ neck.{u} S) (w : List (NB (neck.{u} S') q))
    (i : Fin (q + 1)) : VsA (w.map (NB.push f)) i = (VsA w i).image (vf f) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.map_cons, VsA_cons, VsA_cons, ih, bv_push, Finset.image_union]

/-! ### Vertex sets of the normal form of an injective simplex -/

lemma face_g {n r : ℕ} (σ : (neck.{u} S) _⦋n⦌) (e : ⦋r⦌ ⟶ ⦋n⦌) :
    ((neck.{u} S).map e.op σ).g = e ≫ σ.g := rfl

lemma face_inj {n r : ℕ} (σ : (neck.{u} S) _⦋n⦌) (hσ : Function.Injective σ.g.toOrderHom)
    (e : ⦋r⦌ ⟶ ⦋n⦌) [Mono e] : Function.Injective ((neck.{u} S).map e.op σ).g.toOrderHom := by
  rw [face_g, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe]
  exact hσ.comp (inj_of_mono e)

/-- **The vertex sets of the normal form of an injective flagged simplex.** -/
theorem vs_normB : ∀ (n : ℕ) (σ : (neck.{u} S) _⦋n⦌) (_ : Function.Injective σ.g.toOrderHom)
    (F : Fl n q) (i : Fin (q + 1)),
    insert (σ.g.toOrderHom 0) (VsA (normB n σ F) i) = (F.S i).image σ.g.toOrderHom := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro σ hσ F i
  classical
  by_cases hU : F.top = Finset.univ
  · by_cases hJ : F.intJ.Nonempty
    · have hjs := F.jn_spec hJ
      set j := F.jn hJ with hjdef
      have hjn : j.val < n := hjs.2.2
      have hj0 : 0 < j.val := hjs.2.1
      rw [normB_J σ F hU hJ, VsA_append]
      have eL := ih j.val (by omega) _ (face_inj σ hσ (ivl 0 j.val n (by omega))) (F.lp j hjs.1) i
      have eR := ih (n - j.val) (by omega) _ (face_inj σ hσ (ivl j.val (n - j.val) n (by omega)))
        (F.rp j (n - j.val) (by omega) hjs.1) i
      rw [face_g] at eL eR
      ext y
      have hL : ∀ y, y ∈ insert ((ivl 0 j.val n (by omega) ≫ σ.g).toOrderHom 0)
          (VsA (normB j.val ((neck.{u} S).map (ivl 0 j.val n (by omega)).op σ) (F.lp j hjs.1)) i) ↔
          ∃ s ∈ F.S i, s.val ≤ j.val ∧ σ.g.toOrderHom s = y := by
        intro y
        rw [eL, Finset.mem_image]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have h1 : t.val < j.val + 1 := t.isLt
          exact ⟨⟨t.val, by omega⟩, (F.mem_lp j hjs.1 i t).1 ht, by simp; omega,
            congrArg σ.g.toOrderHom (Fin.ext (by simp))⟩
        · rintro ⟨s, hs, hsj, rfl⟩
          refine ⟨⟨s.val, show s.val < j.val + 1 by omega⟩, (F.mem_lp j hjs.1 i _).2 (memv rfl hs), ?_⟩
          change σ.g.toOrderHom ((ivl 0 j.val n _).toOrderHom _) = _
          congr 1
          try exact Fin.ext (by simp)
      have hR : ∀ y, y ∈ insert ((ivl j.val (n - j.val) n (by omega) ≫ σ.g).toOrderHom 0)
          (VsA (normB (n - j.val) ((neck.{u} S).map (ivl j.val (n - j.val) n (by omega)).op σ)
            (F.rp j (n - j.val) (by omega) hjs.1)) i) ↔
          ∃ s ∈ F.S i, j.val ≤ s.val ∧ σ.g.toOrderHom s = y := by
        intro y
        rw [eR, Finset.mem_image]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have h1 : t.val < n - j.val + 1 := t.isLt
          exact ⟨⟨j.val + t.val, by omega⟩, (F.mem_rp j (n - j.val) (by omega) hjs.1 i t).1 ht, by simp,
            congrArg σ.g.toOrderHom (Fin.ext (by simp))⟩
        · rintro ⟨s, hs, hsj, rfl⟩
          have h2 : s.val < n + 1 := s.isLt
          refine ⟨⟨s.val - j.val, show s.val - j.val < n - j.val + 1 by omega⟩,
            (F.mem_rp j (n - j.val) (by omega) hjs.1 i _).2 (memv (by simp; omega) hs), ?_⟩
          change σ.g.toOrderHom ((ivl j.val (n - j.val) n _).toOrderHom _) = _
          congr 1
          try exact Fin.ext (by simp; omega)
      have h0 : (ivl 0 j.val n (by omega) ≫ σ.g).toOrderHom 0 = σ.g.toOrderHom 0 := by
        change σ.g.toOrderHom ((ivl 0 j.val n _).toOrderHom 0) = _
        congr 1
      have hj' : (ivl j.val (n - j.val) n (by omega) ≫ σ.g).toOrderHom 0 = σ.g.toOrderHom j := by
        change σ.g.toOrderHom ((ivl j.val (n - j.val) n _).toOrderHom 0) = _
        congr 1
      rw [h0] at hL
      rw [hj'] at hR
      have hjF : j ∈ F.S i := F.mono (Fin.zero_le i) hjs.1
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (rfl | hA | hB)
        · exact ⟨0, F.zero_mem i, rfl⟩
        · obtain ⟨s, hs, -, rfl⟩ := (hL y).1 (Finset.mem_insert_of_mem hA)
          exact ⟨s, hs, rfl⟩
        · obtain ⟨s, hs, -, rfl⟩ := (hR y).1 (Finset.mem_insert_of_mem hB)
          exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        by_cases hsj : s.val ≤ j.val
        · rcases Finset.mem_insert.1 ((hL _).2 ⟨s, hs, hsj, rfl⟩) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases Finset.mem_insert.1 ((hR _).2 ⟨s, hs, by omega, rfl⟩) with h | h
          · rcases Finset.mem_insert.1 ((hL _).2 ⟨j, hjF, le_rfl, h.symm⟩) with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h)
    · rw [normB_ez σ F hU hJ, ezB_eq σ F (𝟙 _) ⟨σ, nonDeg_of_inj σ hσ⟩ (by simp)]
      cases n with
      | zero =>
        change insert _ ∅ = _
        ext y
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_image]
        constructor
        · rintro rfl; exact ⟨0, F.zero_mem i, rfl⟩
        · rintro ⟨s, -, rfl⟩
          rw [show s = 0 from Subsingleton.elim (α := Fin 1) _ _]
      | succ m =>
        change insert _ (bv ⟨m, σ, F.push (𝟙 _) _ _⟩ i ∪ ∅) = _
        rw [Finset.union_empty]
        unfold bv
        simp only [Fl.push_id]
        exact Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (F.zero_mem i))
  · rw [normB_ne σ F hU]
    have hlt : F.top.card - 1 < n := by
      have h1 : F.top.card < (Finset.univ : Finset (Fin (n + 1))).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 hU)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := F.top_ne.card_pos
      omega
    have e := ih _ hlt _ (face_inj σ hσ F.eU) F.restr i
    rw [face_g] at e
    have h0 : (F.eU ≫ σ.g).toOrderHom 0 = σ.g.toOrderHom 0 := by
      change σ.g.toOrderHom (F.eU.toOrderHom 0) = _
      rw [F.eU_zero]
    rw [h0] at e
    rw [e]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (F.mem_pull _ _ _ i t).1 ht, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, ht⟩ := mem_range_embU F.top F.top_ne (F.S_le_top i hs)
      refine ⟨t, (F.mem_pull _ _ _ i t).2 (by rw [ht]; exact hs), ?_⟩
      change σ.g.toOrderHom (F.eU.toOrderHom t) = _
      rw [ht]

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
