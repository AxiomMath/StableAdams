module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparison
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

end StableAdams.SectionedFibrationClassification
