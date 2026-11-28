module

public import StableAdams.GroupTheory.Perm.TranspositionWord
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Block calculus for words of adjacent transpositions

Shifting a word acts on a suffix, in-range words act on a prefix, every permutation of a list
is realized by an in-range word, and on a list without duplicates the final list determines
the permutation of positions.
-/

namespace StableAdams.SectionedFibrationClassification.Shuffle

variable {α : Type*}

/-- All letters of `w` are in range for lists of length `n`. -/
def InRange (n : ℕ) (w : List ℕ) : Prop := ∀ i ∈ w, i + 2 ≤ n

lemma swapAt_shift_append : ∀ (i : ℕ) (l m : List α),
    swapAt (i + l.length) (l ++ m) = l ++ swapAt i m
  | _, [], _ => rfl
  | i, a :: l, m => by
    rw [List.length_cons, ← Nat.add_assoc, List.cons_append, swapAt_succ_cons,
      swapAt_shift_append i l m]; rfl

lemma act_shift_append (w : List ℕ) (l m : List α) :
    act (w.map (· + l.length)) (l ++ m) = l ++ act w m := by
  induction w generalizing m with
  | nil => rfl
  | cons i w ih => simp [swapAt_shift_append, ih]

lemma swapAt_append_of_lt : ∀ (i : ℕ) (l m : List α), i + 2 ≤ l.length →
    swapAt i (l ++ m) = swapAt i l ++ m
  | 0, [], _, h => by simp at h
  | 0, [_], _, h => by simp at h
  | 0, _ :: _ :: _, _, _ => rfl
  | _ + 1, [], _, h => by simp at h
  | i + 1, a :: l, m, h => by
    simp [swapAt_append_of_lt i l m (by simpa using h)]

lemma act_append_of_inRange (w : List ℕ) (l m : List α) (hw : InRange l.length w) :
    act w (l ++ m) = act w l ++ m := by
  induction w generalizing l with
  | nil => rfl
  | cons i w ih =>
    simp only [act_cons]
    rw [swapAt_append_of_lt i l m (hw i List.mem_cons_self),
      ih _ (fun j hj => by simpa using hw j (List.mem_cons_of_mem _ hj))]

lemma act_reverse_act (w : List ℕ) (L : List α) : act w.reverse (act w L) = L := by
  induction w generalizing L with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons, act_append, act_cons, ih, act_nil, swapAt_swapAt]

/-- Every permutation of a list is realized by an in-range word. -/
theorem exists_word_of_perm [DecidableEq α] :
    ∀ {l l' : List α}, l.Perm l' → ∃ w, InRange l.length w ∧ act w l = l'
  | l, [], h => ⟨[], fun _ h => by simp at h, by simpa using h⟩
  | l, x :: m', h => by
    have hx : x ∈ l := h.symm.subset List.mem_cons_self
    set p := l.idxOf x with hp
    have hpl : p < l.length := List.idxOf_lt_length_iff.2 hx
    set E := l.eraseIdx p
    have hl : l = E.insertIdx p x := by
      have := List.insertIdx_eraseIdx_getElem hpl
      rw [List.getElem_idxOf] at this
      exact this.symm
    have hEl : E.length + 1 = l.length := by
      rw [List.length_eraseIdx_of_lt hpl]; omega
    have hmove : act (List.range p).reverse l = x :: E := by
      have h1 : act (List.range p) (x :: E) = l := by
        rw [act_range_cons p x E (by omega), ← hl]
      rw [← h1, act_reverse_act]
    have hperm : E.Perm m' := by
      have : (x :: E).Perm (x :: m') := by
        refine List.Perm.trans ?_ h
        rw [hl]; exact (List.perm_insertIdx x E (by omega)).symm
      exact List.Perm.cons_inv this
    obtain ⟨w', hw', hact⟩ := exists_word_of_perm hperm
    refine ⟨(List.range p).reverse ++ w'.map (· + 1), ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · have := List.mem_range.1 (List.mem_reverse.1 hi); omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        have := hw' j hj; omega
    · rw [act_append, hmove, act_shift_cons, hact]
termination_by l l' _ => l'.length

/-- On a list without duplicates, the final list determines the permutation of positions. -/
theorem act_range_eq_of_nodup {l : List α} (hl : l.Nodup) {w w' : List ℕ}
    (h : act w l = act w' l) : act w (List.range l.length) = act w' (List.range l.length) := by
  have hl' : l = (List.finRange l.length).map l.get := (List.map_get_finRange l).symm
  have hinj : Function.Injective l.get := List.nodup_iff_injective_get.1 hl
  have key : act w (List.finRange l.length) = act w' (List.finRange l.length) := by
    apply List.map_injective_iff.2 hinj
    rw [← act_map, ← act_map, ← hl']
    exact h
  rw [← List.map_coe_finRange_eq_range, act_map, act_map, key]

end StableAdams.SectionedFibrationClassification.Shuffle
