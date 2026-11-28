module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Weak homotopy equivalences

Weak homotopy equivalences of topological spaces, defined through path components and
Mathlib's cubical homotopy groups `π_ n X x`, and the induced class of weak equivalences of
simplicial sets: `f` is a weak equivalence when its geometric realization is a weak homotopy
equivalence. This is the classical class used for the Kan–Quillen structure.
-/

open CategoryTheory
open scoped Topology.Homotopy

universe u v w

namespace StableAdams.GammaSpaceHomotopyTheory

section Top

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map induced on path components. -/
def zerothMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => .mk (f x)) fun _ _ p => ZerothHomotopy.sound (p.map f.continuous)

@[simp] lemma zerothMap_mk (f : C(X, Y)) (x : X) :
    zerothMap f (.mk x) = .mk (f x) := rfl

lemma zerothMap_id : zerothMap (ContinuousMap.id X) = id := by
  funext a; induction a; rfl

lemma zerothMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    zerothMap (g.comp f) = zerothMap g ∘ zerothMap f := by
  funext a; induction a; rfl

/-- Postcomposition of generalized loops. -/
def genLoopMap {N : Type*} (f : C(X, Y)) (x : X) (p : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp p.1, fun z hz => by
    change f (p.1 z) = f x
    rw [p.2 z hz]⟩

/-- The map induced on homotopy groups `π_N`. -/
def homotopyGroupMap (N : Type*) (f : C(X, Y)) (x : X) :
    HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (genLoopMap f x) fun _ _ h => h.comp_continuousMap f

@[simp] lemma homotopyGroupMap_mk (N : Type*) (f : C(X, Y)) (x : X) (p : Ω^ N X x) :
    homotopyGroupMap N f x (Quotient.mk _ p) = Quotient.mk _ (genLoopMap f x p) := rfl

lemma homotopyGroupMap_id (N : Type*) (x : X) :
    homotopyGroupMap N (ContinuousMap.id X) x = id := by
  funext a
  induction a using Quotient.inductionOn
  rfl

lemma homotopyGroupMap_comp (N : Type*) (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    homotopyGroupMap N (g.comp f) x = homotopyGroupMap N g (f x) ∘ homotopyGroupMap N f x := by
  funext a
  induction a using Quotient.inductionOn
  rfl

/-- A weak homotopy equivalence: bijective on path components and on every positive-dimensional
cubical homotopy group at every basepoint. -/
def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (zerothMap f) ∧
    ∀ (n : ℕ) (x : X), Function.Bijective (homotopyGroupMap (Fin (n + 1)) f x)

namespace IsWeakHomotopyEquivalence

lemma id : IsWeakHomotopyEquivalence (ContinuousMap.id X) :=
  ⟨by rw [zerothMap_id]; exact Function.bijective_id,
    fun n x => by rw [homotopyGroupMap_id]; exact Function.bijective_id⟩

lemma comp {g : C(Y, Z)} {f : C(X, Y)} (hg : IsWeakHomotopyEquivalence g)
    (hf : IsWeakHomotopyEquivalence f) : IsWeakHomotopyEquivalence (g.comp f) :=
  ⟨by rw [zerothMap_comp]; exact hg.1.comp hf.1,
    fun n x => by rw [homotopyGroupMap_comp]; exact (hg.2 n (f x)).comp (hf.2 n x)⟩

/-- Left cancellation: if `g` and `g ∘ f` are weak homotopy equivalences, so is `f`. -/
lemma of_comp_left {g : C(Y, Z)} {f : C(X, Y)} (hg : IsWeakHomotopyEquivalence g)
    (hgf : IsWeakHomotopyEquivalence (g.comp f)) : IsWeakHomotopyEquivalence f := by
  refine ⟨?_, fun n x => ?_⟩
  · have h := hgf.1
    rw [zerothMap_comp] at h
    exact ⟨h.injective.of_comp, fun b => by
      obtain ⟨a, ha⟩ := h.2 (zerothMap g b)
      exact ⟨a, hg.1.injective ha⟩⟩
  · have h := hgf.2 n x
    rw [homotopyGroupMap_comp] at h
    exact ⟨h.injective.of_comp, fun b => by
      obtain ⟨a, ha⟩ := h.2 (homotopyGroupMap _ g (f x) b)
      exact ⟨a, (hg.2 n (f x)).injective ha⟩⟩

/-- A homeomorphism is a weak homotopy equivalence. -/
lemma of_homeomorph (e : X ≃ₜ Y) : IsWeakHomotopyEquivalence (e : C(X, Y)) := by
  have h1 : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by ext; simp
  have h2 : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by ext; simp
  refine ⟨?_, fun n x => ?_⟩
  · refine Function.bijective_iff_has_inverse.2 ⟨zerothMap (e.symm : C(Y, X)), ?_, ?_⟩
    · intro a; rw [← Function.comp_apply (f := zerothMap _), ← zerothMap_comp, h1, zerothMap_id]
      rfl
    · intro a; rw [← Function.comp_apply (f := zerothMap _), ← zerothMap_comp, h2, zerothMap_id]
      rfl
  · refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · induction a using Quotient.inductionOn with | h p => ?_
      induction b using Quotient.inductionOn with | h q => ?_
      apply Quotient.sound
      have hpq : ContinuousMap.HomotopicRel ((e : C(X, Y)).comp p.1) ((e : C(X, Y)).comp q.1)
          (Cube.boundary (Fin (n + 1))) := Quotient.exact hab
      have := hpq.comp_continuousMap (e.symm : C(Y, X))
      rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, h1,
        ContinuousMap.id_comp, ContinuousMap.id_comp] at this
      exact this
    · induction b using Quotient.inductionOn with
      | h p =>
        have hp : ∀ z ∈ Cube.boundary (Fin (n + 1)), ((e.symm : C(Y, X)).comp p.1) z = x := by
          intro z hz
          change e.symm (p.1 z) = x
          rw [p.2 z hz]; simp
        refine ⟨Quotient.mk _ ⟨(e.symm : C(Y, X)).comp p.1, hp⟩, ?_⟩
        apply Quotient.sound
        have : (e : C(X, Y)).comp ((e.symm : C(Y, X)).comp p.1) = p.1 := by
          rw [← ContinuousMap.comp_assoc, h2, ContinuousMap.id_comp]
        change ContinuousMap.HomotopicRel ((e : C(X, Y)).comp ((e.symm : C(Y, X)).comp p.1))
          p.1 _
        rw [this]
        exact ContinuousMap.HomotopicRel.refl _

end IsWeakHomotopyEquivalence

end Top

/-! ### Weak equivalences of simplicial sets -/

namespace SSetW

/-- A map of simplicial sets is a weak equivalence when its geometric realization is a weak
homotopy equivalence. -/
def IsWeakEquivalence {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  IsWeakHomotopyEquivalence (SSet.toTop.map f).hom

/-- The class of weak equivalences of simplicial sets. -/
def weakEquivalences : MorphismProperty SSet.{u} := fun _ _ f => IsWeakEquivalence f

lemma isWeakEquivalence_id (A : SSet.{u}) : IsWeakEquivalence (𝟙 A) := by
  unfold IsWeakEquivalence
  rw [CategoryTheory.Functor.map_id, TopCat.hom_id]
  exact IsWeakHomotopyEquivalence.id

lemma IsWeakEquivalence.comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ≫ g) := by
  unfold IsWeakEquivalence at *
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp]
  exact hg.comp hf

lemma IsWeakEquivalence.of_comp_left {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hg : IsWeakEquivalence g) (hfg : IsWeakEquivalence (f ≫ g)) : IsWeakEquivalence f := by
  unfold IsWeakEquivalence at *
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hfg
  exact hg.of_comp_left hfg

lemma isWeakEquivalence_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] : IsWeakEquivalence f := by
  unfold IsWeakEquivalence
  exact IsWeakHomotopyEquivalence.of_homeomorph (TopCat.homeoOfIso (asIso (SSet.toTop.map f)))

instance : (weakEquivalences.{u}).IsMultiplicative where
  id_mem A := isWeakEquivalence_id A
  comp_mem _ _ hf hg := hf.comp hg

lemma isomorphisms_le : MorphismProperty.isomorphisms SSet.{u} ≤ weakEquivalences := by
  intro _ _ f (hf : IsIso f)
  exact isWeakEquivalence_of_isIso f

end SSetW

end StableAdams.GammaSpaceHomotopyTheory
