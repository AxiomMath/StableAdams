module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Pushout
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SingularQuotient

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- `f(A) ⊆ B`. -/
def MapsTo (A : X.Subcomplex) (B : Y.Subcomplex) : Prop := SSet.Subcomplex.range (A.ι ≫ f) ≤ B

/-- The restriction `A ⟶ B`. -/
def rest {A : X.Subcomplex} {B : Y.Subcomplex} (h : MapsTo f A B) : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
  SSet.Subcomplex.lift (A.ι ≫ f) h

theorem rest_ι {A : X.Subcomplex} {B : Y.Subcomplex} (h : MapsTo f A B) : rest f h ≫ B.ι = A.ι ≫ f := rfl

/-- The restriction of `f` to `A → B` is a weak equivalence. -/
def WeakOn (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∃ h : MapsTo f A B, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rest f h)

variable {f}

theorem WeakOn.congr {A A' : X.Subcomplex} {B B' : Y.Subcomplex} (hA : A = A') (hB : B = B')
    (h : WeakOn f A B) : WeakOn f A' B' := by
  subst hA; subst hB; exact h

theorem mapsTo_sup {A₁ A₂ : X.Subcomplex} {B₁ B₂ : Y.Subcomplex} (h₁ : MapsTo f A₁ B₁) (h₂ : MapsTo f A₂ B₂) :
    MapsTo f (A₁ ⊔ A₂) (B₁ ⊔ B₂) := by
  intro k y hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := hy
  rcases hx with hx | hx
  · exact Or.inl (h₁ k ⟨⟨x, hx⟩, rfl⟩)
  · exact Or.inr (h₂ k ⟨⟨x, hx⟩, rfl⟩)

variable (f) in
/-- The empty union. -/
theorem weakOn_bot : WeakOn f ⊥ ⊥ := by
  have h : MapsTo f ⊥ ⊥ := by
    intro k y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy
    exact hx.elim
  refine ⟨h, ?_⟩
  have : IsIso (rest f h) := ⟨⟨SSet.Subcomplex.isInitialBot.to _, SSet.Subcomplex.isInitialBot.hom_ext _ _,
    SSet.Subcomplex.isInitialBot.hom_ext _ _⟩⟩
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **Gluing on a union of two subcomplexes.** -/
theorem WeakOn.sup {A₁ A₂ : X.Subcomplex} {B₁ B₂ : Y.Subcomplex} (h₁ : WeakOn f A₁ B₁) (h₂ : WeakOn f A₂ B₂)
    (h₃ : WeakOn f (A₁ ⊓ A₂) (B₁ ⊓ B₂)) : WeakOn f (A₁ ⊔ A₂) (B₁ ⊔ B₂) := by
  obtain ⟨m₁, w₁⟩ := h₁
  obtain ⟨m₂, w₂⟩ := h₂
  obtain ⟨m₃, w₃⟩ := h₃
  refine ⟨mapsTo_sup m₁ m₂, ?_⟩
  exact StableAdams.ArithmeticFractureSquare.SharpRetractive.weak_of_pushout
    (SSet.Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (A₁ ⊓ A₂) A₁ A₂ (A₁ ⊔ A₂)))
    (SSet.Subcomplex.BicartSq.isPushout (⟨rfl, rfl⟩ : SSet.Subcomplex.BicartSq (B₁ ⊓ B₂) B₁ B₂ (B₁ ⊔ B₂)))
    (rest f m₁) (rest f m₂) (rest f m₃) ((cancel_mono B₁.ι).1 rfl) ((cancel_mono B₂.ι).1 rfl) w₁ w₂ w₃
    (rest f (mapsTo_sup m₁ m₂)) ((cancel_mono (B₁ ⊔ B₂).ι).1 rfl) ((cancel_mono (B₁ ⊔ B₂).ι).1 rfl)

theorem subcomplex_sup_inf {Z : SSet.{u}} (A₁ A₂ C : Z.Subcomplex) : (A₁ ⊔ A₂) ⊓ C = A₁ ⊓ C ⊔ A₂ ⊓ C := by
  ext k x
  change (x ∈ A₁.obj k ∨ x ∈ A₂.obj k) ∧ x ∈ C.obj k ↔ (x ∈ A₁.obj k ∧ x ∈ C.obj k) ∨ (x ∈ A₂.obj k ∧ x ∈ C.obj k)
  tauto

theorem finset_sup_inf {α : Type*} [DecidableEq α] {Z : SSet.{u}} (A : α → Z.Subcomplex) (C : Z.Subcomplex)
    (s : Finset α) : s.sup A ⊓ C = s.sup (fun a => A a ⊓ C) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sup_insert, Finset.sup_insert, subcomplex_sup_inf, ih]

/-- **Finite gluing**: weak on every nonempty finite intersection implies weak on the finite union. -/
theorem weakOn_finset_sup {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (A : α → X.Subcomplex) (B : α → Y.Subcomplex),
      (∀ t ⊆ s, t.Nonempty → WeakOn f (t.inf A) (t.inf B)) → WeakOn f (s.sup A) (s.sup B) := by
  induction s using Finset.induction_on with
  | empty => intro A B _; simpa using weakOn_bot f
  | insert b s hb ih =>
    intro A B hyp
    rw [Finset.sup_insert, Finset.sup_insert]
    have hb' : WeakOn f (A b) (B b) :=
      (hyp {b} (by simp) (by simp)).congr (Finset.inf_singleton) (Finset.inf_singleton)
    have hs : WeakOn f (s.sup A) (s.sup B) :=
      ih A B fun t ht hn => hyp t (ht.trans (Finset.subset_insert _ _)) hn
    refine hb'.sup hs ?_
    have hI : WeakOn f (s.sup fun a => A a ⊓ A b) (s.sup fun a => B a ⊓ B b) := by
      refine ih (fun a => A a ⊓ A b) (fun a => B a ⊓ B b) fun t ht hn => ?_
      refine (hyp (insert b t) (Finset.insert_subset_insert b ht) (Finset.insert_nonempty b t)).congr ?_ ?_
      · rw [Finset.inf_insert, show (fun a => A a ⊓ A b) = A ⊓ fun _ => A b from rfl, Finset.inf_inf,
          Finset.inf_const hn, inf_comm]
      · rw [Finset.inf_insert, show (fun a => B a ⊓ B b) = B ⊓ fun _ => B b from rfl, Finset.inf_inf,
          Finset.inf_const hn, inf_comm]
    refine hI.congr ?_ ?_
    · rw [← finset_sup_inf, inf_comm]
    · rw [← finset_sup_inf, inf_comm]


end StableAdams.ArithmeticFractureSquare.SingularQuotient
