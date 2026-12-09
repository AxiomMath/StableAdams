module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.WeakEquivalenceOnUnion
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open Set Topology StableAdams.ArithmeticFractureSquare.NDR

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.StrictFibreGluing

structure HEPSystem (X : Type u) [TopologicalSpace X] where
  good : Set (Set X)
  empty_mem : ∅ ∈ good
  union_mem : ∀ {A B}, A ∈ good → B ∈ good → A ∪ B ∈ good
  inter_mem : ∀ {A B}, A ∈ good → B ∈ good → A ∩ B ∈ good
  closed : ∀ {A}, A ∈ good → IsClosed A
  relative : ∀ {A B}, A ∈ good → B ∈ good →
    IsClosedHEP.{u} (Subtype.val ⁻¹' B : Set A)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem HEPSystem.finset_sup (H : HEPSystem X) {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → Set X) (h : ∀ a ∈ s, A a ∈ H.good) :
    s.sup A ∈ H.good := by
  induction s using Finset.induction_on with
  | empty => exact H.empty_mem
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    exact H.union_mem (h a (Finset.mem_insert_self _ _))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem weakOn_finset_sup (f : C(X, Y)) (CX : HEPSystem X) (CY : HEPSystem Y)
    {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (A : α → Set X) (B : α → Set Y),
      (∀ a ∈ s, A a ∈ CX.good) → (∀ a ∈ s, B a ∈ CY.good) →
      (∀ t ⊆ s, t.Nonempty → WeakOn f (t.inf A) (t.inf B)) →
      WeakOn f (s.sup A) (s.sup B) := by
  induction s using Finset.induction_on with
  | empty => intro A B _ _ _; simpa using weakOn_empty f
  | insert b s hb ih =>
    intro A B hA hB hyp
    have hAb := hA b (Finset.mem_insert_self _ _)
    have hBb := hB b (Finset.mem_insert_self _ _)
    have hAs : ∀ a ∈ s, A a ∈ CX.good := fun a ha => hA a (Finset.mem_insert_of_mem ha)
    have hBs : ∀ a ∈ s, B a ∈ CY.good := fun a ha => hB a (Finset.mem_insert_of_mem ha)
    have hAu := CX.finset_sup s A hAs
    have hBu := CY.finset_sup s B hBs
    rw [Finset.sup_insert, Finset.sup_insert]
    have hb' : WeakOn f (A b) (B b) :=
      (hyp {b} (by simp) (by simp)).congr f Finset.inf_singleton Finset.inf_singleton
    have hs : WeakOn f (s.sup A) (s.sup B) :=
      ih A B hAs hBs fun t ht hn => hyp t (ht.trans (Finset.subset_insert _ _)) hn
    refine WeakOn.union f (CX.closed hAb) (CX.closed hAu)
      (CY.closed hBb) (CY.closed hBu) (CX.relative hAb hAu) (CY.relative hBb hBu) hb' hs ?_
    have hI : WeakOn f (s.sup fun a => A a ⊓ A b) (s.sup fun a => B a ⊓ B b) := by
      refine ih (fun a => A a ⊓ A b) (fun a => B a ⊓ B b)
        (fun a ha => CX.inter_mem (hAs a ha) hAb)
        (fun a ha => CY.inter_mem (hBs a ha) hBb) fun t ht hn => ?_
      refine (hyp (insert b t) (Finset.insert_subset_insert b ht)
        (Finset.insert_nonempty b t)).congr f ?_ ?_
      · rw [Finset.inf_insert, show (fun a => A a ⊓ A b) = A ⊓ fun _ => A b from rfl,
          Finset.inf_inf, Finset.inf_const hn, inf_comm]
      · rw [Finset.inf_insert, show (fun a => B a ⊓ B b) = B ⊓ fun _ => B b from rfl,
          Finset.inf_inf, Finset.inf_const hn, inf_comm]
    refine hI.congr f ?_ ?_
    · rw [← Finset.sup_inf_distrib_right, inf_comm]
    · rw [← Finset.sup_inf_distrib_right, inf_comm]

end StableAdams.ArithmeticFractureSquare.StrictFibreGluing
