module

public import StableAdams.CategoryTheory.Monoidal.Permutative.Basic
public import StableAdams.CategoryTheory.Monoidal.Braided.ShuffleCoherence
public import StableAdams.GroupTheory.Perm.TranspositionWordBlocks
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Shuffles in a permutative category, at the level of arrows

For a permutative category `P` and a family `x : ι → P.Obj`, `wordVal x w l : P.Mor` is the
arrow underlying the shuffle `wordFam x w l`. Because `P` is strict, shuffles compose with
the tensor on the nose: shifted words are left whiskerings, in-range words are right
whiskerings, the symmetry between two ordered blocks is a shuffle, and on lists without
duplicates a shuffle is determined by its final list.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification.PermCat

open Shuffle

universe u

variable {P : PermCat.{u}} {ι : Type*} (x : ι → P.Obj)

/-- The ordered tensor of an index list is strictly multiplicative. -/
lemma tensorFam_append : ∀ (l m : List ι),
    (tensorFam x (l ++ m) : P.Ob) = P.tensorOb (tensorFam x l) (tensorFam x m)
  | [], m => (P.unit_tensorOb _).symm
  | k :: l, m => by
    change P.tensorOb (x k) (tensorFam x (l ++ m)) = P.tensorOb (P.tensorOb (x k) _) _
    rw [tensorFam_append l m, P.tensorOb_assoc]

lemma tensorFam_singleton (k : ι) : (tensorFam x [k] : P.Ob) = x k := P.tensorOb_unit _

/-- The arrow underlying an adjacent symmetry. -/
def swapVal (i : ℕ) (l : List ι) : P.Mor := ((swapFam x i l : _ ⟶ _) : ArrowCat.Hom _ _ _).val

/-- The arrow underlying a shuffle. -/
def wordVal (w : List ℕ) (l : List ι) : P.Mor := ((wordFam x w l : _ ⟶ _) : ArrowCat.Hom _ _ _).val

lemma src_wordVal (w : List ℕ) (l : List ι) : P.src (wordVal x w l) = tensorFam x l :=
  ((wordFam x w l : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_wordVal (w : List ℕ) (l : List ι) : P.tgt (wordVal x w l) = tensorFam x (act w l) :=
  ((wordFam x w l : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

lemma src_swapVal (i : ℕ) (l : List ι) : P.src (swapVal x i l) = tensorFam x l :=
  ((swapFam x i l : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_swapVal (i : ℕ) (l : List ι) : P.tgt (swapVal x i l) = tensorFam x (swapAt i l) :=
  ((swapFam x i l : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

@[simp] lemma wordVal_nil (l : List ι) : wordVal x [] l = P.ident (tensorFam x l) := rfl

lemma wordVal_cons (i : ℕ) (w : List ℕ) (l : List ι) :
    wordVal x (i :: w) l = P.comp (swapVal x i l) (wordVal x w (swapAt i l))
      ((tgt_swapVal x i l).trans (src_wordVal x w _).symm) := rfl

lemma swapVal_zero (a b : ι) (l : List ι) :
    swapVal x 0 (a :: b :: l) = P.tensorMor (P.sym (x a) (x b)) (P.ident (tensorFam x l)) := by
  exact (ArrowCat.ident_comp' P.toArrowCat _ _ _).trans (ArrowCat.comp_ident' P.toArrowCat _ _ _)

lemma swapVal_succ (i : ℕ) (a : ι) (l : List ι) :
    swapVal x (i + 1) (a :: l) = P.tensorMor (P.ident (x a)) (swapVal x i l) := rfl

lemma swapVal_of_le : ∀ (i : ℕ) (l : List ι), l.length ≤ i + 1 →
    swapVal x i l = P.ident (tensorFam x l)
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | i + 1, a :: l, h => by
    rw [swapVal_succ, swapVal_of_le i l (by simpa using h), P.tensor_ident]; rfl

lemma wordVal_append (u v : List ℕ) (l : List ι) :
    wordVal x (u ++ v) l = P.comp (wordVal x u l) (wordVal x v (act u l))
      ((tgt_wordVal x u l).trans (src_wordVal x v _).symm) := by
  obtain ⟨e, he⟩ := Out.eqToHom_of_eq (wordFam_append x u v l)
  have := congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val) he
  simp only [ArrowCat.comp_val, ArrowCat.eqToHom_val, ArrowCat.comp_ident'] at this
  exact this

/-- **Coherence on lists without duplicates**: the arrow of a shuffle depends only on the
final list. -/
theorem wordVal_eq_of_nodup {l : List ι} (hl : l.Nodup) {w w' : List ℕ}
    (h : act w l = act w' l) : wordVal x w l = wordVal x w' l := by
  obtain ⟨e, he⟩ := wordFam_eq_of_act_range_eq x l (act_range_eq_of_nodup hl h)
  have := congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val) he
  simp only [ArrowCat.comp_val, ArrowCat.eqToHom_val, ArrowCat.comp_ident'] at this
  exact this

/-! ### Whiskering -/

lemma swapVal_shift (i : ℕ) : ∀ (l m : List ι),
    swapVal x (i + l.length) (l ++ m) = P.tensorMor (P.ident (tensorFam x l)) (swapVal x i m)
  | [], m => (P.unit_tensorMor _).symm
  | a :: l, m => by
    change swapVal x (i + l.length + 1) (a :: (l ++ m)) = _
    rw [swapVal_succ, swapVal_shift i l m, ← P.tensorMor_assoc, P.tensor_ident]; rfl

lemma wordVal_shift (w : List ℕ) (l m : List ι) :
    wordVal x (w.map (· + l.length)) (l ++ m) =
      P.tensorMor (P.ident (tensorFam x l)) (wordVal x w m) := by
  induction w generalizing m with
  | nil =>
    simp only [List.map_nil, wordVal_nil, P.tensor_ident]
    rw [tensorFam_append]
  | cons i w ih =>
    rw [List.map_cons, wordVal_cons, wordVal_cons]
    rw [ArrowCat.comp_congr P.toArrowCat (swapVal_shift x i l m)
      (by rw [swapAt_shift_append, ih])]
    rw [← P.tensor_comp _ _ _ _ (by rw [P.tgt_ident, P.src_ident]), ArrowCat.ident_comp']

lemma swapVal_append_of_lt : ∀ (i : ℕ) (l m : List ι), i + 2 ≤ l.length →
    swapVal x i (l ++ m) = P.tensorMor (swapVal x i l) (P.ident (tensorFam x m))
  | 0, [], _, h => by simp at h
  | 0, [_], _, h => by simp at h
  | 0, a :: b :: l, m, _ => by
    change swapVal x 0 (a :: b :: (l ++ m)) = _
    rw [swapVal_zero, swapVal_zero, P.tensorMor_assoc, P.tensor_ident, tensorFam_append]
  | _ + 1, [], _, h => by simp at h
  | i + 1, a :: l, m, h => by
    change swapVal x (i + 1) (a :: (l ++ m)) = _
    rw [swapVal_succ, swapVal_succ, swapVal_append_of_lt i l m (by simpa using h),
      P.tensorMor_assoc]

lemma wordVal_append_of_inRange (w : List ℕ) (l m : List ι) (hw : InRange l.length w) :
    wordVal x w (l ++ m) = P.tensorMor (wordVal x w l) (P.ident (tensorFam x m)) := by
  induction w generalizing l with
  | nil =>
    simp only [wordVal_nil, P.tensor_ident]
    rw [tensorFam_append]
  | cons i w ih =>
    have hi : i + 2 ≤ l.length := hw i List.mem_cons_self
    have hw' : InRange (swapAt i l).length w := by
      rw [length_swapAt]; exact fun j hj => hw j (List.mem_cons_of_mem _ hj)
    rw [wordVal_cons, wordVal_cons]
    rw [ArrowCat.comp_congr P.toArrowCat (swapVal_append_of_lt x i l m hi)
      (by rw [swapAt_append_of_lt i l m hi, ih _ hw'])]
    rw [← P.tensor_comp _ _ _ _ _ (by rw [P.tgt_ident, P.src_ident]), ArrowCat.ident_comp']

/-! ### Block symmetries are shuffles -/

omit x in
/-- The forward hexagon at the level of arrows. -/
lemma sym_tensor_right (a b c : P.Ob) :
    P.sym a (P.tensorOb b c) = P.comp (P.tensorMor (P.sym a b) (P.ident c))
      (P.tensorMor (P.ident b) (P.sym a c))
      (by rw [P.tgt_tensor, P.src_tensor, P.tgt_sym, P.tgt_ident, P.src_ident, P.src_sym,
        P.tensorOb_assoc]) := by
  have h := congrArg (fun f => ((f : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
    (BraidedCategory.hexagon_forward (C := P.Obj) a b c)
  calc P.sym a (P.tensorOb b c)
      = P.comp (P.ident _) (P.comp (P.sym a (P.tensorOb b c)) (P.ident _) _) _ :=
        ((ArrowCat.ident_comp' P.toArrowCat _ _ _).trans
          (ArrowCat.comp_ident' P.toArrowCat _ _ _)).symm
    _ = P.comp (P.tensorMor (P.sym a b) (P.ident c))
          (P.comp (P.ident _) (P.tensorMor (P.ident b) (P.sym a c)) _) _ := h
    _ = _ := ArrowCat.comp_congr P.toArrowCat rfl (ArrowCat.ident_comp' P.toArrowCat _ _ _) _

/-- The symmetry `σ(a, ⊗m)` is the shuffle moving `a` past the block `m`. -/
lemma sym_eq_wordVal_range (a : ι) : ∀ m : List ι,
    P.sym (x a) (tensorFam x m) = wordVal x (List.range m.length) (a :: m)
  | [] => by
    change P.sym (x a) P.unit = P.ident (P.tensorOb (x a) P.unit)
    rw [P.sym_unit_right, P.tensorOb_unit]
  | b :: m => by
    have ih := sym_eq_wordVal_range a m
    change P.sym (x a) (P.tensorOb (x b) (tensorFam x m)) = _
    rw [sym_tensor_right, List.length_cons, List.range_succ_eq_map, wordVal_cons]
    refine ArrowCat.comp_congr P.toArrowCat (swapVal_zero x a b m).symm ?_ _
    have := wordVal_shift x (List.range m.length) [b] (a :: m)
    simp only [List.length_singleton] at this
    change _ = wordVal x ((List.range m.length).map (· + 1)) ([b] ++ (a :: m))
    rw [this, ← ih, tensorFam_singleton]

/-- The symmetry between two ordered blocks is a shuffle with final list `m ++ l`. -/
theorem exists_wordVal_eq_sym : ∀ l m : List ι,
    ∃ w, act w (l ++ m) = m ++ l ∧ wordVal x w (l ++ m) = P.sym (tensorFam x l) (tensorFam x m)
  | [], m => ⟨[], by simp, by rw [wordVal_nil, List.nil_append]; exact (P.sym_unit_left _).symm⟩
  | a :: l, m => by
    obtain ⟨w', hw', hval⟩ := exists_wordVal_eq_sym l m
    have hin : InRange (a :: m).length (List.range m.length) := by
      intro i hi; have := List.mem_range.1 hi; simp; omega
    refine ⟨w'.map (· + 1) ++ List.range m.length, ?_, ?_⟩
    · rw [act_append, List.cons_append, act_shift_cons, hw', ← List.cons_append,
        act_append_of_inRange _ _ _ hin, act_range_cons _ _ _ le_rfl, List.insertIdx_length_self]
      simp
    · rw [wordVal_append]
      change _ = P.sym (P.tensorOb (x a) (tensorFam x l)) (tensorFam x m)
      rw [P.hexagon]
      refine ArrowCat.comp_congr P.toArrowCat ?_ ?_ _
      · have := wordVal_shift x w' [a] (l ++ m)
        simp only [List.length_singleton] at this
        change wordVal x (w'.map (· + 1)) ([a] ++ (l ++ m)) = _
        rw [this, hval, tensorFam_singleton]
      · rw [show act (w'.map (· + 1)) (a :: l ++ m) = (a :: m) ++ l by
          rw [List.cons_append, act_shift_cons, hw']; rfl]
        rw [wordVal_append_of_inRange x _ _ _ hin, ← sym_eq_wordVal_range]

/-! ### The block and unit clauses of shuffle coherence -/

end StableAdams.SectionedFibrationClassification.PermCat
