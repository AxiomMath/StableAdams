module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Pushout
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SharpRetractive

variable {E B : SSet.{u}} (p : E ⟶ B)

def SharpOn (A : E.Subcomplex) : Prop := IsSharp (A.ι ≫ p)

theorem sharpOn_bot : SharpOn p ⊥ := by
  intro A A' a a' t ht _
  let q := (⊥ : E.Subcomplex).ι ≫ p
  have empty (C : SSet.{u}) (c : C ⟶ B) (n) (x : (pullback q c).obj n) : False :=
    ((pullback.fst q c).app n x).2
  let g : pullback q a' ⟶ pullback q a :=
    { app := fun n => TypeCat.ofHom fun x => (empty A' a' n x).elim
      naturality := fun n n' θ => by
        apply ConcreteCategory.hom_ext
        intro x
        exact (empty A' a' n x).elim }
  have h1 : sharpMap q a a' t ht ≫ g = 𝟙 _ := by
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ fun x => (empty A a n x).elim
  have h2 : g ≫ sharpMap q a a' t ht = 𝟙 _ := by
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ fun x => (empty A' a' n x).elim
  have : IsIso (sharpMap q a a' t ht) := ⟨⟨g, h1, h2⟩⟩
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

theorem SharpOn.sup {A C : E.Subcomplex}
    (hA : SharpOn p A) (hC : SharpOn p C) (hI : SharpOn p (A ⊓ C)) :
    SharpOn p (A ⊔ C) := by
  exact isSharp_of_pushout
    (SSet.Subcomplex.BicartSq.isPushout
      (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (A ⊓ C) A C (A ⊔ C)))
    ((A ⊔ C).ι ≫ p) rfl rfl rfl rfl hI hA hC

theorem subcomplex_sup_inf (A C D : E.Subcomplex) :
    (A ⊔ C) ⊓ D = A ⊓ D ⊔ C ⊓ D := by
  ext n x
  change (x ∈ A.obj n ∨ x ∈ C.obj n) ∧ x ∈ D.obj n ↔
    (x ∈ A.obj n ∧ x ∈ D.obj n) ∨ (x ∈ C.obj n ∧ x ∈ D.obj n)
  tauto

theorem finset_sup_inf {α : Type*} [DecidableEq α] (A : α → E.Subcomplex)
    (C : E.Subcomplex) (s : Finset α) :
    s.sup A ⊓ C = s.sup (fun a => A a ⊓ C) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert, subcomplex_sup_inf, ih]

theorem sharpOn_finset_sup {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (A : α → E.Subcomplex),
      (∀ t ⊆ s, t.Nonempty → SharpOn p (t.inf A)) → SharpOn p (s.sup A) := by
  induction s using Finset.induction_on with
  | empty => intro A _; simpa using sharpOn_bot p
  | insert b s hb ih =>
    intro A hyp
    rw [Finset.sup_insert]
    have hb' : SharpOn p (A b) := by
      simpa only [Finset.inf_singleton] using hyp {b} (by simp) (by simp)
    have hs : SharpOn p (s.sup A) :=
      ih A fun t ht hn => hyp t (ht.trans (Finset.subset_insert _ _)) hn
    refine SharpOn.sup p hb' hs ?_
    have hI : SharpOn p (s.sup fun a => A a ⊓ A b) := by
      refine ih (fun a => A a ⊓ A b) fun t ht hn => ?_
      have hh := hyp (insert b t) (Finset.insert_subset_insert b ht)
        (Finset.insert_nonempty b t)
      rw [Finset.inf_insert] at hh
      rw [show (fun a => A a ⊓ A b) = A ⊓ fun _ => A b from rfl,
        Finset.inf_inf, Finset.inf_const hn, inf_comm]
      exact hh
    rwa [← finset_sup_inf, inf_comm] at hI

end StableAdams.ArithmeticFractureSquare.SharpRetractive
