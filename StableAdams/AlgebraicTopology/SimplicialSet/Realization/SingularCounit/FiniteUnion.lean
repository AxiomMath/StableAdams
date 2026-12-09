module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.SubcomplexHEPSystem
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.SingularCounitTriad

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.StrictFibreGluing

variable (T : TopCat.{u})

def singularCarrier (A : Set T) : Set (SSet.toTop.obj (TopCat.toSSet.obj T)) :=
  realizedCarrier (singSub T A)

def singularCarrierHomeo (A : Set T) :
    SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of A)) ≃ₜ singularCarrier T A :=
  (isClosedEmbedding_toTop_singMap T A).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_toTop_singMap T A))

theorem singularCarrierHomeo_val (A : Set T)
    (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of A))) :
    (singularCarrierHomeo T A x).1 = SSet.toTop.map (singMap T A) x := rfl

theorem counit_mapsTo (A : Set T) :
    MapsTo (sSetTopAdj.counit.app T).hom (singularCarrier T A) A := by
  intro x hx
  obtain ⟨p, hp⟩ := (singularCarrierHomeo T A).surjective ⟨x, hx⟩
  have hp' := congrArg Subtype.val hp
  rw [singularCarrierHomeo_val] at hp'
  change SSet.toTop.map (singMap T A) p = x at hp'
  rw [← hp', counit_singMap_apply]
  exact (sSetTopAdj.counit.app (TopCat.of A) p).2

theorem counit_weakOn (A : Set T) :
    WeakOn (sSetTopAdj.counit.app T).hom (singularCarrier T A) A := by
  refine ⟨counit_mapsTo T A, ?_⟩
  refine isWeak_of_homeo_square (singularCarrierHomeo T A) (Homeomorph.refl A)
    (φ := (sSetTopAdj.counit.app (TopCat.of A)).hom) (fun p => ?_)
    (KanQuillen.isWeakHomotopyEquivalence_counit _)
  apply Subtype.ext
  exact counit_singMap_apply T A p

theorem singularCarrier_inter (A B : Set T) :
    singularCarrier T (A ∩ B) = singularCarrier T A ∩ singularCarrier T B := by
  rw [singularCarrier, ← singSub_inter, realizedCarrier_inf]
  rfl

theorem singularCarrier_finset_inf {α : Type*} [DecidableEq α] (s : Finset α)
    (A : α → Set T) (hn : s.Nonempty) :
    singularCarrier T (s.inf A) = s.inf (fun a => singularCarrier T (A a)) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hn).elim
  | insert b s hb ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.inf_insert, Finset.inf_insert]
      exact (singularCarrier_inter T (A b) (s.inf A)).trans
        (congrArg (fun C => singularCarrier T (A b) ∩ C) (ih hs))
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
      subst he
      simp

theorem counit_finite_union (C : HEPSystem T) {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → Set T) (hA : ∀ a ∈ s, A a ∈ C.good) :
    WeakOn (sSetTopAdj.counit.app T).hom
      (s.sup (fun a => singularCarrier T (A a))) (s.sup A) := by
  refine weakOn_finset_sup _ (realizationSystem (TopCat.toSSet.obj T)) C s
    (fun a => singularCarrier T (A a)) A (fun a _ => ⟨singSub T (A a), rfl⟩) hA ?_
  intro t _ hn
  rw [← singularCarrier_finset_inf T t A hn]
  exact counit_weakOn T (t.inf A)

end StableAdams.ArithmeticFractureSquare.StrictFibreGluing
