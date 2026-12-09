module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Relative sequential cell maps have the left lifting property

Generic, in any category with pushouts: for a class `P` and a map of sequences `α : D ⟶ E` (indexed by
`ℕ`, transitions `D_i ⟶ D_{i+1}` and `E_i ⟶ E_{i+1}`, given as `Functor.ofSequence`) such that

* `α_0 ∈ P.llp`, and
* every relative latching map `E_i ⊔_{D_i} D_{i+1} ⟶ E_{i+1}` lies in `P.llp`,

the induced map of colimits `colim D ⟶ colim E` lies in `P.llp` (**`llp_colimMap_of_relLatching`**). The lift
is built successively through the relative stages (the argument of the replacement sequence in the record
`symmetric-filtered-fibrant-colimit-comparison`).
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RelCell

variable {𝒞 : Type*} [Category 𝒞] [HasPushouts 𝒞]

section Stage

variable {dD : ℕ → 𝒞} {dE : ℕ → 𝒞} (fD : ∀ i, dD i ⟶ dD (i + 1)) (fE : ∀ i, dE i ⟶ dE (i + 1))
  (a : ∀ i, dD i ⟶ dE i) (ha : ∀ i, fD i ≫ a (i + 1) = a i ≫ fE i)

/-- The relative latching map `E_i ⊔_{D_i} D_{i+1} ⟶ E_{i+1}`. -/
noncomputable def relLatch (i : ℕ) : pushout (a i) (fD i) ⟶ dE (i + 1) :=
  pushout.desc (fE i) (a (i + 1)) (ha i).symm

variable {X Y : 𝒞} (p : X ⟶ Y) (t : ∀ i, dD i ⟶ X) (b : ∀ i, dE i ⟶ Y)
  (ht : ∀ i, fD i ≫ t (i + 1) = t i) (hb : ∀ i, fE i ≫ b (i + 1) = b i)
  (w : ∀ i, t i ≫ p = a i ≫ b i)

/-- The successive lifts `l_i : E_i ⟶ X` with `a_i ≫ l_i = t_i` and `l_i ≫ p = b_i`. -/
noncomputable def stage (h0 : HasLiftingProperty (a 0) p)
    (hs : ∀ i, HasLiftingProperty (relLatch fD fE a ha i) p) :
    ∀ i, {l : dE i ⟶ X // a i ≫ l = t i ∧ l ≫ p = b i}
  | 0 => ⟨(CommSq.mk (w 0)).lift, (CommSq.mk (w 0)).fac_left, (CommSq.mk (w 0)).fac_right⟩
  | i + 1 =>
    let l := stage h0 hs i
    let u : pushout (a i) (fD i) ⟶ X := pushout.desc l.1 (t (i + 1)) (by rw [l.2.1, ht])
    have sq : CommSq u (relLatch fD fE a ha i) p (b (i + 1)) := ⟨by
      apply pushout.hom_ext
      · rw [pushout.inl_desc_assoc, l.2.2, relLatch, pushout.inl_desc_assoc, hb]
      · rw [pushout.inr_desc_assoc, w, relLatch, pushout.inr_desc_assoc]⟩
    ⟨sq.lift, by
      have := sq.fac_left
      constructor
      · have e := congrArg (fun g => pushout.inr (a i) (fD i) ≫ g) this
        simp only [u, relLatch, pushout.inr_desc_assoc, pushout.inr_desc] at e
        exact e
      · exact sq.fac_right⟩

lemma stage_compat (h0 : HasLiftingProperty (a 0) p)
    (hs : ∀ i, HasLiftingProperty (relLatch fD fE a ha i) p) (i : ℕ) :
    fE i ≫ (stage fD fE a ha p t b ht hb w h0 hs (i + 1)).1 = (stage fD fE a ha p t b ht hb w h0 hs i).1 := by
  let l := stage fD fE a ha p t b ht hb w h0 hs i
  let u : pushout (a i) (fD i) ⟶ X := pushout.desc l.1 (t (i + 1)) (by rw [l.2.1, ht])
  have sq : CommSq u (relLatch fD fE a ha i) p (b (i + 1)) := ⟨by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, l.2.2, relLatch, pushout.inl_desc_assoc, hb]
    · rw [pushout.inr_desc_assoc, w, relLatch, pushout.inr_desc_assoc]⟩
  change fE i ≫ sq.lift = l.1
  have e := congrArg (fun g => pushout.inl (a i) (fD i) ≫ g) sq.fac_left
  simp only [u, relLatch, pushout.inl_desc_assoc, pushout.inl_desc] at e
  exact e

end Stage

section Colim

variable {dD : ℕ → 𝒞} {dE : ℕ → 𝒞} (fD : ∀ i, dD i ⟶ dD (i + 1)) (fE : ∀ i, dE i ⟶ dE (i + 1))
  (a : ∀ i, dD i ⟶ dE i) (ha : ∀ i, fD i ≫ a (i + 1) = a i ≫ fE i)

/-- The map of sequences determined by `a`. -/
def seqMap : Functor.ofSequence fD ⟶ Functor.ofSequence fE :=
  NatTrans.ofSequence a fun n => by
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]; exact ha n

omit [HasPushouts 𝒞] in
lemma seq_map_comp {F : ℕ ⥤ 𝒞} {Z : 𝒞} (l : ∀ i, F.obj i ⟶ Z)
    (hl : ∀ i, F.map (homOfLE (Nat.le_succ i)) ≫ l (i + 1) = l i) {i j : ℕ} (hij : i ≤ j) :
    F.map (homOfLE hij) ≫ l j = l i := by
  induction j, hij using Nat.le_induction with
  | base => rw [show homOfLE (le_refl i) = 𝟙 i from rfl, CategoryTheory.Functor.map_id, Category.id_comp]
  | succ j hij ih =>
    rw [show homOfLE (Nat.le_succ_of_le hij) = homOfLE hij ≫ homOfLE (Nat.le_succ j) from rfl,
      CategoryTheory.Functor.map_comp, Category.assoc, hl, ih]

/-- A family of maps out of a sequence compatible with consecutive transitions is a cocone. -/
def seqCocone {Z : 𝒞} (l : ∀ i, dE i ⟶ Z) (hl : ∀ i, fE i ≫ l (i + 1) = l i) :
    Cocone (Functor.ofSequence fE) where
  pt := Z
  ι :=
    { app := l
      naturality := fun _ _ g =>
        (seq_map_comp (F := Functor.ofSequence fE) l (fun i => by
          rw [Functor.ofSequence_map_homOfLE_succ]; exact hl i) (leOfHom g)).trans
          (Category.comp_id _).symm }

/-- **Relative sequential cell maps have the left lifting property** against every `p` against which
`α_0` and all relative latching maps lift. -/
theorem hasLiftingProperty_colimMap [HasColimitsOfShape ℕ 𝒞] {X Y : 𝒞} (p : X ⟶ Y)
    (h0 : HasLiftingProperty (a 0) p) (hs : ∀ i, HasLiftingProperty (relLatch fD fE a ha i) p) :
    HasLiftingProperty (colimMap (seqMap fD fE a ha)) p := by
  refine ⟨fun {T B} sq => ?_⟩
  let t : ∀ i, dD i ⟶ X := fun i => colimit.ι (Functor.ofSequence fD) i ≫ T
  let b : ∀ i, dE i ⟶ Y := fun i => colimit.ι (Functor.ofSequence fE) i ≫ B
  have eD : ∀ i, fD i ≫ colimit.ι (Functor.ofSequence fD) (i + 1) = colimit.ι (Functor.ofSequence fD) i :=
    fun i => by
      have := colimit.w (Functor.ofSequence fD) (homOfLE (Nat.le_succ i))
      simp only [Functor.ofSequence_map_homOfLE_succ] at this
      exact this
  have eE : ∀ i, fE i ≫ colimit.ι (Functor.ofSequence fE) (i + 1) = colimit.ι (Functor.ofSequence fE) i :=
    fun i => by
      have := colimit.w (Functor.ofSequence fE) (homOfLE (Nat.le_succ i))
      simp only [Functor.ofSequence_map_homOfLE_succ] at this
      exact this
  have ht : ∀ i, fD i ≫ t (i + 1) = t i := fun i =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) (eD i))
  have hb : ∀ i, fE i ≫ b (i + 1) = b i := fun i =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ B) (eE i))
  have eα : ∀ i, colimit.ι (Functor.ofSequence fD) i ≫ colimMap (seqMap fD fE a ha) =
      a i ≫ colimit.ι (Functor.ofSequence fE) i := fun i => ι_colimMap _ i
  have w : ∀ i, t i ≫ p = a i ≫ b i := fun i =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B) (eα i)).trans (Category.assoc _ _ _))))
  let st := stage fD fE a ha p t b ht hb w h0 hs
  let L : colimit (Functor.ofSequence fE) ⟶ X :=
    colimit.desc _ (seqCocone fE (fun i => (st i).1) (stage_compat fD fE a ha p t b ht hb w h0 hs))
  refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
  · apply colimit.hom_ext; intro i
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L) (eα i))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    have eL : colimit.ι (Functor.ofSequence fE) i ≫ L = (st i).1 := colimit.ι_desc _ i
    exact (congrArg (a i ≫ ·) eL).trans (st i).2.1
  · apply colimit.hom_ext; intro i
    have eL : colimit.ι (Functor.ofSequence fE) i ≫ L = (st i).1 := colimit.ι_desc _ i
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) eL)).trans (st i).2.2

/-- The `llp` form. -/
theorem llp_colimMap_of_relLatching [HasColimitsOfShape ℕ 𝒞] (P : MorphismProperty 𝒞)
    (h0 : P.llp (a 0)) (hs : ∀ i, P.llp (relLatch fD fE a ha i)) :
    P.llp (colimMap (seqMap fD fE a ha)) :=
  fun _ _ p hp => hasLiftingProperty_colimMap fD fE a ha p (h0 p hp) (fun i => hs i p hp)

end Colim

end StableAdams.ConnectiveComplexKTheory.SymStab.RelCell
