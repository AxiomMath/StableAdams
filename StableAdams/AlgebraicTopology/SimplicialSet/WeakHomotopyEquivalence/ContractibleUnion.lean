module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.Pushout
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite unions of weakly contractible subcomplexes

If every nonempty subfamily of a nonempty finite family of subcomplexes has a weakly contractible
intersection, then the union is weakly contractible: induct on the family, writing the union with one
more member as the pushout of the two inclusions of their intersection (itself a union of the smaller
family of intersections), and compare it with the span of points by the mono gluing lemma.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace ContrUnionU

open SSet StableAdams.GammaSpaceHomotopyTheory MonoGlueU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- A simplicial set is weakly contractible when its map to the point is a weak equivalence. -/
def WContr (K : SSet.{u}) : Prop := SSetW.IsWeakEquivalence (terminal.from K)

lemma weq_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] : WeakEquivalence f :=
  ((KQ.fibration_weakEquivalence_iff f).2 (MorphismProperty.rlp_of_isIso _ f)).2

variable {X : SSet.{u}}

/-- **Two weakly contractible subcomplexes with weakly contractible intersection.** -/
theorem wcontr_sup (A B : X.Subcomplex) (hA : WContr A) (hB : WContr B) (hAB : WContr (A ⊓ B : X.Subcomplex)) :
    WContr (A ⊔ B : X.Subcomplex) := by
  have sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have hp := sq.isPushout
  let T : SSet.{u} := ⊤_ SSet.{u}
  let f₁ : ((A ⊓ B : X.Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u}) := Subcomplex.homOfLE sq.le₁₂
  let f₂ : ((A ⊓ B : X.Subcomplex) : SSet.{u}) ⟶ (B : SSet.{u}) := Subcomplex.homOfLE sq.le₁₃
  have hw := pushout_weq f₁ f₂ (𝟙 T) (𝟙 T) (terminal.from _) (terminal.from _) (terminal.from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _) hA hB hAB
  have hT : IsIso (terminal.from (pushout (𝟙 T) (𝟙 T))) := by
    have e : terminal.from (pushout (𝟙 T) (𝟙 T)) = inv (pushout.inl (𝟙 T) (𝟙 T)) ≫ 𝟙 T := by
      rw [IsIso.eq_inv_comp]; exact terminal.hom_ext _ _
    rw [e]; infer_instance
  have e : terminal.from ((A ⊔ B : X.Subcomplex) : SSet.{u}) = hp.isoPushout.hom ≫
      pushout.map f₁ f₂ (𝟙 T) (𝟙 T) (terminal.from _) (terminal.from _) (terminal.from _)
        (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ terminal.from (pushout (𝟙 T) (𝟙 T)) :=
    terminal.hom_ext _ _
  unfold WContr
  rw [e, ← KanQuillen.weakEquivalence_iff]
  haveI := weq_of_isIso hp.isoPushout.hom
  haveI := weq_of_isIso (terminal.from (pushout (𝟙 T) (𝟙 T)))
  haveI := (KanQuillen.weakEquivalence_iff _).2 hw
  infer_instance

lemma inf_finset_sup {ι : Type*} [DecidableEq ι] (a : X.Subcomplex) (s : Finset ι) (f : ι → X.Subcomplex) :
    a ⊓ s.sup f = s.sup (fun i => a ⊓ f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih, inf_comm, Subfunctor.max_min, inf_comm (f b), inf_comm (s.sup f)]

/-- **Finite unions of subcomplexes with weakly contractible intersections** (indexed by a finset). -/
theorem wcontr_finset_sup {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) :
    ∀ B : ι → X.Subcomplex, (∀ t ⊆ s, t.Nonempty → WContr (t.inf B : X.Subcomplex)) →
      WContr (s.sup B : X.Subcomplex) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro B hB
    have := hB {a} subset_rfl (Finset.singleton_nonempty a)
    rw [Finset.inf_singleton] at this
    rwa [Finset.sup_singleton]
  | cons a s h hs ih =>
    intro B hB
    rw [Finset.sup_cons]
    have hBa : WContr (B a) := by
      have := hB {a} (by simp) (Finset.singleton_nonempty a)
      rwa [Finset.inf_singleton] at this
    have hU : WContr (s.sup B : X.Subcomplex) :=
      ih B fun t ht hne => hB t (ht.trans (Finset.subset_cons h)) hne
    have hI : WContr (B a ⊓ s.sup B : X.Subcomplex) := by
      rw [inf_finset_sup]
      refine ih (fun i => B a ⊓ B i) fun t ht hne => ?_
      have := hB (Finset.cons a t (fun ha => h (ht ha))) (Finset.cons_subset_cons.2 ht) (Finset.cons_nonempty _)
      rw [Finset.inf_cons] at this
      have e : t.inf (fun i => B a ⊓ B i) = B a ⊓ t.inf B := by
        change t.inf ((fun _ => B a) ⊓ B) = _
        rw [Finset.inf_inf, Finset.inf_const hne]
      rwa [e]
    exact wcontr_sup _ _ hBa hU hI

end ContrUnionU

open ContrUnionU in
/-- **Finite contractible-subobject union.** Let `A₁, …, A_{m+1}` be subcomplexes of a simplicial set
such that every nonempty subfamily has a nonempty weakly contractible intersection. Then their union is
weakly contractible. -/
theorem finite_contractible_subobject_union {X : SSet.{u}} {m : ℕ} (A : Fin (m + 1) → X.Subcomplex)
    (h : ∀ t : Finset (Fin (m + 1)), t.Nonempty →
      ((t.inf A).obj (op ⦋0⦌)).Nonempty ∧ WContr (t.inf A : X.Subcomplex)) :
    WContr (⨆ i, A i : X.Subcomplex) := by
  have := wcontr_finset_sup (s := Finset.univ) Finset.univ_nonempty A fun t _ hne => (h t hne).2
  rwa [Finset.sup_univ_eq_iSup] at this

end StableAdams.SectionedFibrationClassification.Univ
