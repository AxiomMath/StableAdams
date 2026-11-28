module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.VertexSetInjective
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlankedWordNormalForm
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `𝔖T(α, ω) ≅ N P_T` for list necklaces, and necklaces are gadgets

* `PS S`: the poset `P_T` of vertex sets `J_T ⊆ U ⊆ V_T`; it has a top element;
* **`psiS S : 𝔖T(α, ω) ⟶ N P_T`**: a `q`-simplex goes to the chain of vertex sets of its normal
  word (simplicial by `vs_flatMap`, `psi_face`); it is injective in every degree (`vs_inj`);
* `bwF l U`: the bead word of `Δ[m₁ + 1] ∨ ⋯` with flags cut out by a chain `U` of `P_T`;
  `vs_bwF`: its normal form has vertex sets `U`, so `psiS` is surjective on list necklaces;
* **`isIso_psiS`** and **`neck_gadget_list`**: for every list necklace `T`, `psiS` is an
  isomorphism `𝔖T(α, ω) ≅ N P_T`, and `N P_T` is weakly contractible (`nerve_PS_wcontr`).
-/

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

variable {q : ℕ}

/-! ### The poset `P_T` -/

/-- **The poset `P_T`** of vertex sets containing the joints. -/
structure PS (S : NShape) : Type u where
  /-- the vertex set -/
  U : Finset (Fin (S.N + 1))
  hJ : S.J ⊆ U

instance psPreorder (S : NShape) : Preorder (PS.{u} S) := Preorder.lift PS.U

lemma PS.ext' {S : NShape} {a b : PS.{u} S} (h : a.U = b.U) : a = b := by
  cases a; cases b; cases h; rfl

/-- The top element. -/
def psTop (S : NShape) : PS.{u} S := ⟨Finset.univ, Finset.subset_univ _⟩

def psTop_terminal (S : NShape) : IsTerminal (psTop.{u} S) :=
  IsTerminal.ofUniqueHom (fun a => homOfLE (show a.U ⊆ Finset.univ from Finset.subset_univ _))
    (fun _ _ => Subsingleton.elim _ _)

/-- **`N P_T` is weakly contractible.** -/
theorem nerve_PS_wcontr (S : NShape) : WContr (nerve (PS.{u} S)) :=
  toPoint_weak_of_terminal (psTop_terminal S)

/-! ### Vertex sets of normal forms -/

variable {S : NShape}

lemma VsA_mono (w : List (NB (neck.{u} S) q)) {i i' : Fin (q + 1)} (h : i ≤ i') :
    VsA w i ⊆ VsA w i' := by
  induction w with
  | nil => exact Finset.Subset.refl _
  | cons b w ih =>
    exact Finset.union_subset_union (Finset.image_subset_image (b.F.mono h)) ih

/-- **Vertex sets of a concatenation of bead normal forms.** -/
lemma vs_flatMap {k : ℕ} (w : List (NB (neck.{u} S) q)) {x y : (neck.{u} S) _⦋0⦌} (hw : Chn x y w)
    (L : NB (neck.{u} S) q → List (NB (neck.{u} S) k)) (i : Fin (k + 1)) (i' : Fin (q + 1))
    (hL : ∀ b ∈ w, insert (b.τ.g.toOrderHom 0) (VsA (L b) i) = bv b i') :
    VsP (pos x) (w.flatMap L) i = VsP (pos x) w i' := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons b r ih =>
    have hx : pos x = b.τ.g.toOrderHom 0 := by rw [← hw.1]; rfl
    have e1 := hL b List.mem_cons_self
    have e2 := ih hw.2 (fun c hc => hL c (List.mem_cons_of_mem _ hc))
    unfold VsP at e2 ⊢
    rw [List.flatMap_cons, VsA_append, VsA_cons]
    have he : b.τ.g.toOrderHom (Fin.last _) ∈ bv b i' := last_mem_bv b i'
    rw [pos_tgt] at e2
    ext v
    have e1' := Finset.ext_iff.1 e1 v
    have e2' := Finset.ext_iff.1 e2 v
    simp only [Finset.mem_insert, Finset.mem_union] at e1' e2' ⊢
    rw [hx]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl (h ▸ zero_mem_bv b i'))
      · exact Or.inr (Or.inl (e1'.1 (Or.inr h)))
      · rcases e2'.1 (Or.inr h) with h' | h'
        · exact Or.inr (Or.inl (h' ▸ he))
        · exact Or.inr (Or.inr h')
    · rintro (h | h | h)
      · exact Or.inl h
      · rcases e1'.2 h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases e2'.2 (Or.inr h) with h' | h'
        · rcases e1'.2 (h' ▸ he) with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
        · exact Or.inr (Or.inr h')

/-! ### The comparison `Ψ` -/

/-- The endpoint hom of a necklace. -/
abbrev HN (S : NShape) : SSet.{u} :=
  EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (nα S) : Rig (neck.{u} S)) (Rig.mk (nω S))

/-- The normal word of a simplex of `𝔖T(α, ω)`. -/
noncomputable abbrev nfw (x : (HN.{u} S).obj (op ⦋q⦌)) : NWord (K := neck.{u} S) q (nα S) (nω S) :=
  (nfEquiv q _ _).symm x

lemma rz_nfw (x : (HN.{u} S).obj (op ⦋q⦌)) : rz (nfw x).1 _ _ (nfw x).2.2 = x :=
  (nfEquiv q _ _).apply_symm_apply x

lemma pos_nα : pos (nα.{u} S) = 0 := rfl

lemma pos_nω : pos (nω.{u} S) = Fin.last _ := rfl

lemma vs_J (x : (HN.{u} S).obj (op ⦋q⦌)) (i : Fin (q + 1)) : S.J ⊆ VsP 0 (nfw x).1 i := by
  intro j hj
  have := joints_mem (nfw x).1 (nfw x).2.2 j hj (Fin.zero_le _) (Fin.le_last _)
  exact Finset.insert_subset_insert _ (VsA_mono _ (Fin.zero_le i)) this

/-- The chain of vertex sets of a simplex. -/
noncomputable def psiC (x : (HN.{u} S).obj (op ⦋q⦌)) : Fin (q + 1) → PS.{u} S :=
  fun i => ⟨VsP 0 (nfw x).1 i, vs_J x i⟩

lemma psiC_mono (x : (HN.{u} S).obj (op ⦋q⦌)) : Monotone (psiC x) := fun _ _ h =>
  show VsP 0 (nfw x).1 _ ⊆ VsP 0 (nfw x).1 _ from Finset.insert_subset_insert _ (VsA_mono _ h)

/-- **The vertex sets of a face or degeneracy.** -/
lemma psi_face {k : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (x : (HN.{u} S).obj (op ⦋q⦌)) (i : Fin (k + 1)) :
    VsP 0 (nfw ((HN.{u} S).map φ.op x)).1 i = VsP 0 (nfw x).1 (φ.toOrderHom i) := by
  have e : (nfw ((HN.{u} S).map φ.op x)).1 =
      (nfw x).1.flatMap fun b => normB (b.m + 1) b.τ (b.F.reidx φ) := by
    refine (nfEquiv_symm k _ _ _).trans ?_
    conv_lhs => rw [← rz_nfw x]
    exact nf_face φ (nfw x).1 _ _ (nfw x).2.2
  rw [e]
  exact vs_flatMap (nfw x).1 (nfw x).2.2 _ i _ fun b hb =>
    vs_normB _ b.τ (normal_inj ((nfw x).2.1 b hb)) _ i

/-- **The comparison `Ψ : 𝔖T(α, ω) ⟶ N P_T`.** -/
noncomputable def psiS (S : NShape) : HN.{u} S ⟶ nerve (PS.{u} S) where
  app U := ↾fun x => (psiC_mono (q := U.unop.len) x).functor
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change (psiC_mono (q := V.unop.len) ((HN.{u} S).map θ x)).functor =
      (nerve (PS.{u} S)).map θ ((psiC_mono (q := U.unop.len) x).functor)
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro i
      exact PS.ext' (psi_face θ.unop x i)
    · intros; exact Subsingleton.elim _ _

lemma psiS_app_obj (U : SimplexCategoryᵒᵖ) (x : (HN.{u} S).obj U) (i : Fin (U.unop.len + 1)) :
    (((psiS S).app U x).obj i).U = VsP 0 (nfw (q := U.unop.len) x).1 i := rfl

/-- **`Ψ` is injective in every degree.** -/
theorem psiS_injective (U : SimplexCategoryᵒᵖ) : Function.Injective ((psiS.{u} S).app U) := by
  intro x x' h
  have hv : ∀ i, VsP 0 (nfw (q := U.unop.len) x).1 i = VsP 0 (nfw (q := U.unop.len) x').1 i := fun i => by
    rw [← psiS_app_obj, ← psiS_app_obj, h]
  have hw := vs_inj _ _ (nfw (q := U.unop.len) x).2.1 (nfw (q := U.unop.len) x').2.1
    (nfw (q := U.unop.len) x).2.2 (nfw (q := U.unop.len) x').2.2 hv
  exact (nfEquiv _ _ _).symm.injective (Subtype.ext hw)

/-! ### Bead words with prescribed flags on list necklaces -/

section List

variable {m : ℕ} {l : List ℕ}

/-- The head flag cut out by `U`. -/
noncomputable def headF (m : ℕ) (l : List ℕ) (U : Fin (q + 1) → Finset (Fin (tot (m :: l) + 1)))
    (hU : Monotone U) (hJ : (shL (m :: l)).J ⊆ U 0) : Fl (m + 1) q :=
  { S := fun i => Finset.univ.filter fun t =>
      (⟨t.val, by have := t.isLt; change t.val < m + 1 + tot l + 1; omega⟩ : Fin (tot (m :: l) + 1)) ∈ U i
    mono := fun i i' h t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hU h ht
    h0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hJ (shL (m :: l)).h0
    hl := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine hJ ((mem_J_shL _ _).2 ?_)
      change isJ (m :: l) (m + 1) = true
      rw [isJ_cons]
      exact Or.inr ⟨le_rfl, by rw [Nat.sub_self]; exact isJ_zero l⟩ }

lemma vf_tailIn (v : Fin (tot l + 1)) : (vf (tailIn.{u} m l) v).val = v.val + (m + 1) := rfl

/-- The shift into the tail. -/
def shT (m : ℕ) (l : List ℕ) (v : Fin (tot l + 1)) : Fin (tot (m :: l) + 1) :=
  ⟨v.val + (m + 1), by have := v.isLt; change _ < m + 1 + tot l + 1; omega⟩

lemma vf_tailIn' (v : Fin (tot l + 1)) : vf (tailIn.{u} m l) v = shT m l v := rfl

/-- The tail chain cut out by `U`. -/
noncomputable def tailU (m : ℕ) (l : List ℕ) (U : Fin (q + 1) → Finset (Fin (tot (m :: l) + 1))) :
    Fin (q + 1) → Finset (Fin (tot l + 1)) :=
  fun i => Finset.univ.filter fun v => shT m l v ∈ U i

lemma tailU_mono (U : Fin (q + 1) → Finset (Fin (tot (m :: l) + 1))) (hU : Monotone U) :
    Monotone (tailU m l U) := fun i i' h v hv => by
  unfold tailU at hv ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hU h hv

lemma tailU_J (U : Fin (q + 1) → Finset (Fin (tot (m :: l) + 1))) (hJ : (shL (m :: l)).J ⊆ U 0) :
    (shL l).J ⊆ tailU m l U 0 := by
  intro (v : Fin (tot l + 1)) hv
  refine (@Finset.mem_filter (Fin (tot l + 1)) (fun v => shT m l v ∈ U 0) _ Finset.univ v).2
    ⟨Finset.mem_univ _, ?_⟩
  refine hJ ((mem_J_shL _ _).2 ?_)
  change isJ (m :: l) (v.val + (m + 1)) = true
  rw [isJ_cons]
  exact Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact (mem_J_shL _ _).1 hv⟩

/-- **The bead word with flags cut out by a chain of vertex sets.** -/
noncomputable def bwF (l : List ℕ) (U : Fin (q + 1) → Finset (Fin (tot l + 1))) (hU : Monotone U)
    (hJ : (shL l).J ⊆ U 0) : List (NB (neck.{u} (shL l)) q) :=
  match l, U, hU, hJ with
  | [], _, _, _ => []
  | m :: l, U, hU, hJ => ⟨m, headB m l, headF m l U hU hJ⟩ ::
      (bwF l (tailU m l U) (tailU_mono U hU) (tailU_J U hJ)).map (NB.push (tailIn m l))

lemma chn_bwF (l : List ℕ) (U : Fin (q + 1) → Finset (Fin (tot l + 1))) (hU : Monotone U)
    (hJ : (shL l).J ⊆ U 0) : Chn (nα (shL l)) (nω (shL l)) (bwF.{u} l U hU hJ) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    refine ⟨vtx_headB_zero m l, ?_⟩
    have e := vtx_headB_last.{u} m l
    have := chn_push (tailIn m l) _ (ih (tailU m l U) (tailU_mono U hU) (tailU_J U hJ))
    rw [tailIn_ω] at this
    exact chn_src e.symm this

lemma flatMap_push_mono' {X Y : SSet.{u}} (g : X ⟶ Y) [Mono g] (w : List (NB X q)) :
    (w.map (NB.push g)).flatMap nB = (w.flatMap nB).map (NB.push g) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
    congr 1
    exact normB_push_mono g _ b.τ b.F

/-- **The normal form of `bwF U` has vertex sets `U`.** -/
theorem vs_bwF (l : List ℕ) (U : Fin (q + 1) → Finset (Fin (tot l + 1))) (hU : Monotone U)
    (hJ : (shL l).J ⊆ U 0) (i : Fin (q + 1)) :
    VsP 0 ((bwF.{u} l U hU hJ).flatMap nB) i = U i := by
  induction l with
  | nil =>
    change insert 0 ∅ = U i
    ext v
    rw [show v = 0 from Subsingleton.elim (α := Fin 1) _ _]
    simp only [Finset.insert_empty, Finset.mem_singleton, true_iff]
    exact hU (Fin.zero_le i) (hJ (shL []).h0)
  | cons m l ih =>
    have e := ih (tailU m l U) (tailU_mono U hU) (tailU_J U hJ)
    change VsP 0 ((⟨m, headB m l, headF m l U hU hJ⟩ :: (bwF.{u} l (tailU m l U) _ _).map
      (NB.push (tailIn m l))).flatMap nB) i = U i
    rw [List.flatMap_cons, flatMap_push_mono']
    unfold VsP at e ⊢
    rw [VsA_append, VsA_push]
    have eh := vs_normB _ (headB.{u} m l) (headB_inj m l) (headF m l U hU hJ) i
    have hmem : ∀ t : Fin (m + 2), t ∈ (headF m l U hU hJ).S i ↔
        (⟨t.val, by have := t.isLt; change t.val < m + 1 + tot l + 1; omega⟩ :
          Fin (tot (m :: l) + 1)) ∈ U i := fun t => by
      unfold headF; simp
    have hJm : (⟨m + 1, by change m + 1 < m + 1 + tot l + 1; omega⟩ : Fin (tot (m :: l) + 1)) ∈
        (shL (m :: l)).J := (mem_J_shL _ _).2 (by
      change isJ (m :: l) (m + 1) = true
      rw [isJ_cons]; exact Or.inr ⟨le_rfl, by rw [Nat.sub_self]; exact isJ_zero l⟩)
    ext v
    have eh' := Finset.ext_iff.1 eh v
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at eh' ⊢
    constructor
    · rintro (h | h | ⟨a, ha, rfl⟩)
      · exact h ▸ hU (Fin.zero_le i) (hJ (shL (m :: l)).h0)
      · obtain ⟨t, ht, rfl⟩ := eh'.1 (Or.inr h)
        exact (hmem t).1 ht
      · have : a ∈ tailU m l U i := by rw [← e]; exact Finset.mem_insert_of_mem ha
        exact ((@Finset.mem_filter (Fin (tot l + 1)) (fun v => shT m l v ∈ U i) _ Finset.univ a).1
          this).2
    · intro hv
      have hvlt : v.val < m + 1 + tot l + 1 := v.isLt
      by_cases hle : v.val ≤ m + 1
      · rcases eh'.2 ⟨⟨v.val, by omega⟩, (hmem _).2 (memv rfl hv), Fin.ext rfl⟩ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hv' : (⟨v.val - (m + 1), by omega⟩ : Fin (tot l + 1)) ∈ tailU m l U i := by
          unfold tailU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact memv (by unfold shT; simp only; omega) hv
        rw [← e] at hv'
        rcases Finset.mem_insert.1 hv' with h | h
        · exfalso
          have := congrArg Fin.val h
          simp at this
          omega
        · exact Or.inr (Or.inr ⟨_, h, Fin.ext (by rw [vf_tailIn]; simp only; omega)⟩)

end List

/-- **`Ψ` is surjective on list necklaces.** -/
theorem psiS_surjective (l : List ℕ) (U : SimplexCategoryᵒᵖ) :
    Function.Surjective ((psiS.{u} (shL l)).app U) := by
  intro c
  let Uc : Fin (U.unop.len + 1) → Finset (Fin (tot l + 1)) := fun i => (c.obj i).U
  have hU : Monotone Uc := fun i i' h => (c.map (homOfLE h)).le
  have hJ : (shL l).J ⊆ Uc 0 := (c.obj 0).hJ
  let x : (HN.{u} (shL l)).obj U := rz (bwF.{u} l Uc hU hJ) _ _ (chn_bwF l Uc hU hJ)
  refine ⟨x, CategoryTheory.Functor.ext (fun i => PS.ext' ?_) (by intros; exact Subsingleton.elim _ _)⟩
  rw [psiS_app_obj]
  have hn : (nfw (q := U.unop.len) x).1 = (bwF.{u} l Uc hU hJ).flatMap nB :=
    (nfEquiv_symm _ _ _ x).trans (nfF_rz_any _ _ _ _)
  rw [hn]
  exact vs_bwF l Uc hU hJ i

instance isIso_psiS (l : List ℕ) : IsIso (psiS.{u} (shL l)) := by
  have : ∀ U, IsIso ((psiS.{u} (shL l)).app U) := fun U =>
    (isIso_iff_bijective _).2 ⟨psiS_injective U, psiS_surjective l U⟩
  exact NatIso.isIso_of_isIso_app _

/-- **List necklaces are gadgets**: their endpoint homs are weakly contractible. -/
theorem neck_gadget_list (l : List ℕ) : WContr (EnrichedCategory.Hom (V := SSet.{u})
    (Rig.mk (nα (shL l)) : Rig (neck.{u} (shL l))) (Rig.mk (nω (shL l)))) :=
  wcontr_of_weak (psiS (shL l)) (SSetW.isWeakEquivalence_of_isIso _) (nerve_PS_wcontr _)

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
