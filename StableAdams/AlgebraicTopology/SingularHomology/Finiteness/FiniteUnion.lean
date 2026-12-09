module

public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.Basic
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory Topology Set

universe u v

namespace StableAdams.AnalyticFiniteHomology

variable {X : Type u} [TopologicalSpace X]

def subsetPreimageHomeomorph (U S : Set X) (h : U ⊆ S) :
    (Subtype.val ⁻¹' U : Set S) ≃ₜ U where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (k : Type u) [Field k] [Finite k]

lemma finiteHomology_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hHU : HasFiniteHomology k (TopCat.of U))
    (hHV : HasFiniteHomology k (TopCat.of V))
    (hHI : HasFiniteHomology k (TopCat.of ↥(U ∩ V))) :
    HasFiniteHomology k (TopCat.of ↥(U ∪ V)) := by
  let U' : Set ↥(U ∪ V) := Subtype.val ⁻¹' U
  let V' : Set ↥(U ∪ V) := Subtype.val ⁻¹' V
  have hcov : U' ∪ V' = univ := by
    ext x
    exact iff_true_intro x.2
  apply finiteHomology_of_two_open k (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) hcov
  · exact finiteHomology_of_homeomorph k (subsetPreimageHomeomorph U (U ∪ V)
      subset_union_left) hHU
  · exact finiteHomology_of_homeomorph k (subsetPreimageHomeomorph V (U ∪ V)
      subset_union_right) hHV
  · exact finiteHomology_of_homeomorph k
      (subsetPreimageHomeomorph (U ∩ V) (U ∪ V)
        (inter_subset_left.trans subset_union_left)) hHI

lemma finiteHomology_finiteUnion {ι : Type v} (s : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ s, IsOpen (U i))
    (hinter : ∀ t : Finset ι, t ⊆ s → t.Nonempty →
      HasFiniteHomology k (TopCat.of ↥(⋂ i ∈ t, U i))) :
    HasFiniteHomology k (TopCat.of ↥(⋃ i ∈ s, U i)) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), U i) := by simp
    exact finiteHomology_of_isEmpty k _
  | @insert a s ha ih =>
    have hA : HasFiniteHomology k (TopCat.of (U a)) := by
      have h := hinter {a} (by simp) (Finset.singleton_nonempty a)
      have heq : (⋂ i ∈ ({a} : Finset ι), U i) = U a := by ext x; simp
      rw [heq] at h
      exact h
    have hB := ih U (fun i hi ↦ hopen i (Finset.mem_insert_of_mem hi))
      (fun t ht hn ↦ hinter t (ht.trans (Finset.subset_insert _ _)) hn)
    have hAB : HasFiniteHomology k (TopCat.of ↥(U a ∩ ⋃ i ∈ s, U i)) := by
      have hg := ih (fun i ↦ U a ∩ U i)
        (fun i hi ↦ (hopen a (Finset.mem_insert_self _ _)).inter
          (hopen i (Finset.mem_insert_of_mem hi))) (fun t ht hn ↦ ?_)
      · have heq : (⋃ i ∈ s, U a ∩ U i) = U a ∩ ⋃ i ∈ s, U i := by
          ext x
          simp only [mem_iUnion, mem_inter_iff]
          aesop
        rw [heq] at hg
        exact hg
      · have heq : (⋂ i ∈ t, U a ∩ U i) = ⋂ i ∈ insert a t, U i := by
          ext x
          simp only [mem_iInter, Finset.mem_insert]
          constructor
          · intro hx i hi
            rcases hi with rfl | hi
            · obtain ⟨j, hj⟩ := hn
              exact (hx j hj).1
            · exact (hx i hi).2
          · intro hx i hi
            exact ⟨hx a (Or.inl rfl), hx i (Or.inr hi)⟩
        rw [heq]
        exact hinter (insert a t) (Finset.insert_subset_insert a ht)
          (Finset.insert_nonempty _ _)
    have hf := finiteHomology_union k (hopen a (Finset.mem_insert_self _ _))
        (isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦ hopen i (Finset.mem_insert_of_mem hi))
        hA hB hAB
    have heq : (⋃ i ∈ insert a s, U i) = U a ∪ ⋃ i ∈ s, U i := by ext x; simp
    rw [heq]
    exact hf

end StableAdams.AnalyticFiniteHomology
