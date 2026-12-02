module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparison
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Shuffle
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# May's comparison `γ` under reindexing

For a pointed map `d : A → B` and a pointed subset `S ⊆ B`, the pullback `d^*S` is the union of the
blocks `A_s = d^*{b₀, s}`, `s ∈ S∖b₀`. The iterated comparison of `a` at `d^*S` factors as the
iterated comparison of the reindexed object `d^𝒜 a` at `S`, followed by the tensor of the block
comparisons `γ_{A_s}(a)` and the shuffle `σ` from the list concatenated in output-fibre order to
the increasing list of `d^*S`.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u w

open RigidSubset Shuffle PermCat

variable {P : PermCat.{u}} {A B : Type w} [DecidableEq A] [LinearOrder A] [DecidableEq B]
  [LinearOrder B] [Fintype A] {a₀ : A} (d : A → B) (b₀ : B)

/-- The block `A_s = d^*{b₀, s}`. -/
def blk (s : {s : B // s ≠ b₀}) : RigidSubset A a₀ := pullback d b₀ (single s)

/-- The concatenation of the increasing lists of the blocks, in output order. -/
def flat (l : List {s : B // s ≠ b₀}) : List {t : A // t ≠ a₀} :=
  (l.map fun s => ordList (blk (a₀ := a₀) d b₀ s)).flatten

variable {d b₀}

omit [LinearOrder B] in
lemma mem_ordList_blk {s : {s : B // s ≠ b₀}} {t : {t : A // t ≠ a₀}} :
    t ∈ ordList (blk (a₀ := a₀) d b₀ s) ↔ d t = s := by
  rw [mem_ordList, blk, mem_pullback]
  simp only [single, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨h | h, hne⟩)
    · exact absurd h t.2
    · exact absurd h hne
    · exact h
  · intro h
    exact Or.inr ⟨Or.inr h, h ▸ s.2⟩

omit [LinearOrder B] in
lemma flat_cons (s : {s : B // s ≠ b₀}) (l : List {s : B // s ≠ b₀}) :
    flat (a₀ := a₀) d b₀ (s :: l) = ordList (blk (a₀ := a₀) d b₀ s) ++ flat d b₀ l := by
  simp [flat]

omit [LinearOrder B] in
lemma mem_flat {l : List {s : B // s ≠ b₀}} {t : {t : A // t ≠ a₀}} :
    t ∈ flat (a₀ := a₀) d b₀ l ↔ ∃ s ∈ l, d t = s := by
  simp only [flat, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, ht⟩
    exact ⟨s, hs, mem_ordList_blk.1 ht⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨_, ⟨s, hs, rfl⟩, mem_ordList_blk.2 ht⟩

omit [LinearOrder B] in
lemma flat_nodup : ∀ {l : List {s : B // s ≠ b₀}}, l.Nodup → (flat (a₀ := a₀) d b₀ l).Nodup
  | [], _ => List.nodup_nil
  | s :: l, h => by
    rw [flat_cons]
    refine List.Nodup.append (ordList_nodup _) (flat_nodup (List.nodup_cons.1 h).2) ?_
    intro t ht ht'
    obtain ⟨s', hs', hts'⟩ := mem_flat.1 ht'
    have hts := mem_ordList_blk.1 ht
    exact (List.nodup_cons.1 h).1 (Subtype.ext (hts.symm.trans hts') ▸ hs')

omit [LinearOrder B] in
lemma ofList_flat : ∀ l : List {s : B // s ≠ b₀},
    ofList (flat (a₀ := a₀) d b₀ l) = pullback d b₀ (ofList l)
  | [] => by simp only [flat, List.map_nil, List.flatten_nil, ofList_nil, pullback_bot]
  | s :: l => by
    rw [flat_cons, ofList_append, ofList_ordList, ofList_flat l, ofList_cons, pullback_sup, blk]

lemma flat_perm (S : RigidSubset B b₀) :
    (flat (a₀ := a₀) d b₀ (ordList S)).Perm (ordList (pullback d b₀ S)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (flat_nodup (ordList_nodup S)) (ordList_nodup _)
  ext t
  rw [List.mem_toFinset, List.mem_toFinset, mem_flat, mem_ordList, mem_pullback]
  constructor
  · rintro ⟨s, hs, hts⟩
    exact Or.inr ⟨hts ▸ mem_ordList.1 hs, hts ▸ s.2⟩
  · rintro (h | ⟨h₁, h₂⟩)
    · exact absurd h t.2
    · exact ⟨⟨d t, h₂⟩, mem_ordList.2 h₁, rfl⟩

variable (d b₀) in
/-- The sorting word from the concatenated block lists to the increasing list of `d^*S`. -/
noncomputable def sortWord (S : RigidSubset B b₀) : List ℕ :=
  Classical.choose (exists_word_of_perm (flat_perm (a₀ := a₀) (d := d) S))

lemma act_sortWord (S : RigidSubset B b₀) :
    act (sortWord (a₀ := a₀) d b₀ S) (flat (a₀ := a₀) d b₀ (ordList S)) =
      ordList (pullback (a₀ := a₀) d b₀ S) :=
  (Classical.choose_spec (exists_word_of_perm (flat_perm (a₀ := a₀) (d := d) S))).2

open MayObj

omit [LinearOrder A] [LinearOrder B] in
lemma reindexObj_cmpVal' (a : MayObj P A a₀) (S T : RigidSubset B b₀) (h : Disj S T) :
    (reindexObj d b₀ a).cmpVal S T h = a.cmpVal _ _ (pullback_disj (a₀ := a₀) (d := d) h) :=
  (ArrowCat.comp_congr P.toArrowCat (ArrowCat.eqToHom_val _) rfl _).trans
    (ArrowCat.ident_comp' P.toArrowCat _ _ _)

attribute [local simp] src_mapVal tgt_mapVal PermCat.src_tensor PermCat.tgt_tensor ArrowCat.src_ident
  ArrowCat.tgt_ident ArrowCat.src_comp ArrowCat.tgt_comp src_cmpVal tgt_cmpVal src_itVal tgt_itVal
  ofList_cons ofList_append tensorFam_cons PermCat.tensorOb_assoc ArrowCat.Hom.src_eq ArrowCat.Hom.tgt_eq
  PermCat.unit_tensorOb PermCat.tensorOb_unit src_wordVal tgt_wordVal

variable (a : MayObj P A a₀)

omit [LinearOrder B] in
/-- **Iterated comparisons of a reindexed object, followed by the block comparisons, are the
iterated comparisons along the concatenated blocks.** -/
theorem itVal_reindex : ∀ (l : List {s : B // s ≠ b₀}) (hl : l.Nodup) (e),
    P.comp (itVal (reindexObj d b₀ a) l hl) (mapVal (fun s => gammaApp a (blk d b₀ s)) l) e =
      itVal a (flat d b₀ l) (flat_nodup hl)
  | [], hl, e => by
    refine (ArrowCat.comp_congr P.toArrowCat (itVal_nil _ hl) rfl _).trans
      ((ArrowCat.ident_comp' P.toArrowCat _ _ _).trans ?_)
    refine Eq.trans ?_ ((itVal_congr a (by simp [flat] : flat (a₀ := a₀) d b₀ [] = []) _
      List.nodup_nil).trans (itVal_nil a _)).symm
    change P.ident P.unit = _
    rw [ofList_nil, a.ob_bot]
  | s :: l, hl, e => by
    have hl₁ := (List.nodup_cons.1 hl).2
    have ih := itVal_reindex l hl₁ (by rw [tgt_itVal, src_mapVal]; rfl)
    have hd : Disj (blk (a₀ := a₀) d b₀ s) (pullback d b₀ (ofList l)) :=
      pullback_disj (disj_single_ofList (List.nodup_cons.1 hl).1)
    refine (ArrowCat.comp_congr P.toArrowCat (itVal_cons _ s l hl) rfl _).trans ?_
    refine (ArrowCat.assoc' P.toArrowCat _ _ _ (by simp) (by simp; rfl) _ (by simp)).trans ?_
    refine (ArrowCat.comp_congr P.toArrowCat rfl
      ((P.tensor_comp _ _ _ _ (by simp; rfl) (by simp; rfl)).symm.trans
        (congrArg₂ P.tensorMor (ArrowCat.ident_comp' P.toArrowCat _ _ _) ih)) _).trans ?_
    have hnd : (ordList (blk (a₀ := a₀) d b₀ s) ++ flat d b₀ l).Nodup :=
      flat_cons (a₀ := a₀) (d := d) s l ▸ flat_nodup hl
    refine Eq.trans ?_ (itVal_congr a (flat_cons (a₀ := a₀) (d := d) s l).symm hnd (flat_nodup hl))
    refine Eq.trans ?_ (itVal_append a _ _ hnd (disj_ofList fun t ht ht' => ?_) (by simp))
    · refine ArrowCat.comp_congr P.toArrowCat ?_ (congrArg₂ P.tensorMor (gammaApp_val a _) rfl) _
      refine (reindexObj_cmpVal' a _ _ _).trans ?_
      exact cmpVal_congr (ofList_ordList _).symm (ofList_flat l).symm _ _
    · exact (List.nodup_append.1 hnd).2.2 t ht t ht' rfl

omit [LinearOrder A] [LinearOrder B] [Fintype A] in
lemma tensorFam_flatten {ι κ : Type*} (x : κ → P.Obj) (L : ι → List κ) :
    ∀ l : List ι, (tensorFam (fun s => (tensorFam x (L s) : P.Obj)) l : P.Ob) =
      tensorFam x ((l.map L).flatten)
  | [] => rfl
  | s :: l => by
    rw [List.map_cons, List.flatten_cons, tensorFam_append, ← tensorFam_flatten x L l]; rfl

/-- **Decomposition of `γ` along a pointed map**:
`γ_{d^*S}(a) = γ_S(d^𝒜 a) ≫ (⊗_{s ∈ S} γ_{A_s}(a)) ≫ σ`, where `σ` is the shuffle from the blocks
concatenated in output order to the increasing list of `d^*S`. -/
theorem gammaApp_pullback_val (S : RigidSubset B b₀) :
    ((gammaApp a (pullback d b₀ S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.comp (P.comp ((gammaApp (reindexObj d b₀ a) S : _ ⟶ _) : ArrowCat.Hom _ _ _).val
          (mapVal (fun s => gammaApp a (blk d b₀ s)) (ordList S))
          ((ArrowCat.Hom.tgt_eq _).trans (src_mapVal _ _).symm))
        (wordVal (singles a) (sortWord (a₀ := a₀) d b₀ S) (flat d b₀ (ordList S)))
        (by rw [P.tgt_comp, tgt_mapVal, src_wordVal]; exact tensorFam_flatten _ _ _) := by
  have hl := flat_nodup (a₀ := a₀) (d := d) (ordList_nodup S)
  rw [gammaApp_val]
  refine (itVal_congr a (act_sortWord S).symm _ (by rw [act_sortWord]; exact ordList_nodup _)).trans ?_
  refine (itVal_act a _ _ hl _ (by rw [tgt_itVal, src_wordVal])).trans ?_
  refine ArrowCat.comp_congr P.toArrowCat ?_ rfl _
  refine (itVal_reindex a _ (ordList_nodup S) (by rw [tgt_itVal, src_mapVal]; rfl)).symm.trans ?_
  exact ArrowCat.comp_congr P.toArrowCat (gammaApp_val _ S).symm rfl _

/-! ### The sorting shuffle is `σ_d(S)` -/

section FibreSort

open GammaSpaceHomotopyTheory

omit [DecidableEq A] [LinearOrder A] [DecidableEq B] [LinearOrder B] [Fintype A] in
lemma ordList_pairwise_lt {X : Type*} [DecidableEq X] [LinearOrder X] {x₀ : X}
    (S : RigidSubset X x₀) : (ordList S).Pairwise (· < ·) :=
  ((Finset.pairwise_sort _ _).and (ordList_nodup S)).imp fun h => lt_of_le_of_ne h.1 h.2

omit [DecidableEq A] [LinearOrder A] [DecidableEq B] [LinearOrder B] [Fintype A] in
/-- **The concatenated blocks are listed by `σ_d(S)`**: for a pointed map `d : m → n`, the list
`d⁻¹(s₁), …, d⁻¹(s_r)` (each fibre increasing) that `sortWord` sorts is the nonbase part of `d^*S`
listed by the permutation `FinPt.fibreSort d S` of Lemma 3.8. -/
theorem flat_ordList_eq_fibreSort {m n : ℕ} (d : Fin (m + 1) → Fin (n + 1))
    (S : RigidSubset (Fin (n + 1)) 0) :
    (flat (a₀ := (0 : Fin (m + 1))) d 0 (ordList S)).map Subtype.val =
      List.ofFn fun i => (FinPt.pre d S.carrier).orderEmbOfFin rfl
        ((FinPt.fibreSort d S.carrier).symm i) := by
  refine List.Perm.eq_of_pairwise
    (le := fun u v => toLex ((d u : ℕ), u) < toLex ((d v : ℕ), v))
    (fun a b _ _ h1 h2 => absurd h2 (lt_asymm h1)) ?_ ?_ ?_
  · rw [List.pairwise_map, flat, List.pairwise_flatten, List.pairwise_map]
    refine ⟨fun l hl => ?_, (ordList_pairwise_lt S).imp_of_mem fun {s₁ s₂} _ _ h x hx y hy => ?_⟩
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
      refine (ordList_pairwise_lt _).imp_of_mem fun {x y} hx hy h => ?_
      rw [mem_ordList_blk] at hx hy
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hx, hy], h⟩)
    · rw [mem_ordList_blk] at hx hy
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
      rw [hx, hy]
      exact h
  · refine List.pairwise_ofFn.2 fun i j hij => ?_
    exact (FinPt.fibreSort_lt_fibreSort_iff d S.carrier ((FinPt.fibreSort d S.carrier).symm i)
      ((FinPt.fibreSort d S.carrier).symm j)).1 (by simpa using hij)
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
    · exact (flat_nodup (ordList_nodup S)).map Subtype.val_injective
    · exact List.nodup_ofFn.2
        (((FinPt.pre d S.carrier).orderEmbOfFin rfl).injective.comp (Equiv.injective _))
    · simp only [List.mem_map, List.mem_ofFn, mem_flat, mem_ordList]
      constructor
      · rintro ⟨t, ⟨s, hs, hts⟩, rfl⟩
        have ht : (t : Fin (m + 1)) ∈ FinPt.pre d S.carrier :=
          FinPt.mem_pre.2 ⟨t.2, Finset.mem_erase.2 ⟨hts ▸ s.2, hts ▸ hs⟩⟩
        refine ⟨FinPt.fibreSort d S.carrier (FinPt.rkFin _ ht), ?_⟩
        rw [Equiv.symm_apply_apply, FinPt.orderEmbOfFin_rkFin]
      · rintro ⟨i, rfl⟩
        have hu := FinPt.mem_pre.1 (Finset.orderEmbOfFin_mem (FinPt.pre d S.carrier) rfl
          ((FinPt.fibreSort d S.carrier).symm i))
        exact ⟨⟨_, hu.1⟩, ⟨⟨_, (Finset.mem_erase.1 hu.2).1⟩, (Finset.mem_erase.1 hu.2).2, rfl⟩, rfl⟩

end FibreSort

end StableAdams.SectionedFibrationClassification
