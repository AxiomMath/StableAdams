module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.FiniteUnion
public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.WeakEquivalenceGluing
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexInclusion
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.SlicedFibre StableAdams.ArithmeticFractureSquare.SlicedSubcomplex

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.StrictFibreGluing

theorem realizedCarrier_finset_sup {K : SSet.{u}} {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → K.Subcomplex) :
    realizedCarrier (s.sup A) = s.sup (fun a => realizedCarrier (A a)) := by
  induction s using Finset.induction_on with
  | empty => exact realizedCarrier_bot
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, realizedCarrier_sup, ih]

variable (T : TopCat.{u}) {α : Type*} [DecidableEq α]
  (s : Finset α) (A : α → Set T)

def sourceUnion : Set (SSet.toTop.obj (TopCat.toSSet.obj T)) :=
  s.sup (fun a => singularCarrier T (A a))

theorem sourceUnion_closedHEP : IsClosedHEP.{u} (sourceUnion T s A) := by
  change IsClosedHEP (s.sup (fun a => realizedCarrier (SingularCounitTriad.singSub T (A a))))
  rw [← realizedCarrier_finset_sup]
  exact realizedCarrier_isClosedHEP _

def collapseAttach (X : Type u) [TopologicalSpace X] (S : Set X) :
    C(S, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit

variable (C : HEPSystem T) (hA : ∀ a ∈ s, A a ∈ C.good)

def collapseCounit :
    C(pushP (collapseAttach _ (sourceUnion T s A)), pushP (collapseAttach T (s.sup A))) :=
  pushMap (collapseAttach _ (sourceUnion T s A)) (collapseAttach T (s.sup A))
    (ContinuousMap.id _) (sSetTopAdj.counit.app T).hom
    (counit_finite_union T C s A hA).choose (fun _ => rfl)

theorem collapseCounit_left (x : SSet.toTop.obj (TopCat.toSSet.obj T)) :
    collapseCounit T s A C hA (Pushout.inB _ x) =
      Pushout.inB _ (sSetTopAdj.counit.app T x) := rfl

theorem collapseCounit_point (x : PUnit.{u + 1}) :
    collapseCounit T s A C hA (Pushout.inX _ x) = Pushout.inX _ x := rfl

theorem collapseCounit_weak (hH : IsClosedHEP.{u} (s.sup A)) :
    IsWeakHomotopyEquivalence (collapseCounit T s A C hA) := by
  have hs := sourceUnion_closedHEP T s A
  exact isWeak_pushMap _ _ (ContinuousMap.id _) (sSetTopAdj.counit.app T).hom
    (counit_finite_union T C s A hA).choose (fun _ => rfl) hs.1 hH.1
    IsWeakHomotopyEquivalence.id (counit_finite_union T C s A hA).choose_spec
    (KanQuillen.isWeakHomotopyEquivalence_counit T) hs hH

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ} (σ : L.nonDegenerate m)
  (b : stdSimplex ℝ (Fin (m + 1))) (hb : ∀ j, 0 < b j)

include hb in
theorem slicedCarrier_finset_sup (As : α → K.Subcomplex) :
    carrier f σ b (s.sup As) = s.sup (fun a => carrier f σ b (As a)) := by
  induction s using Finset.induction_on with
  | empty => exact slicedCarrier_bot f σ b
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, carrier_sup f σ b hb, ih]

def slicedCollapseCounit (As : α → K.Subcomplex) :=
  collapseCounit (TopCat.of (ActualFibre f σ b)) s
    (fun a => carrier f σ b (As a)) (slicedSystem f σ b hb) (fun a _ => ⟨As a, rfl⟩)

theorem slicedCollapseCounit_weak (As : α → K.Subcomplex) :
    IsWeakHomotopyEquivalence (slicedCollapseCounit s f σ b hb As) := by
  apply collapseCounit_weak
  rw [← slicedCarrier_finset_sup s f σ b hb]
  exact carrier_isClosedHEP f σ b _ hb

theorem slicedCollapseCounit_left (As : α → K.Subcomplex)
    (x : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (ActualFibre f σ b)))) :
    slicedCollapseCounit s f σ b hb As (Pushout.inB _ x) =
      Pushout.inB _ (sSetTopAdj.counit.app (TopCat.of (ActualFibre f σ b)) x) := rfl

theorem slicedCollapseCounit_point (As : α → K.Subcomplex) (x : PUnit.{u + 1}) :
    slicedCollapseCounit s f σ b hb As (Pushout.inX _ x) = Pushout.inX _ x := rfl

end StableAdams.ArithmeticFractureSquare.StrictFibreGluing
