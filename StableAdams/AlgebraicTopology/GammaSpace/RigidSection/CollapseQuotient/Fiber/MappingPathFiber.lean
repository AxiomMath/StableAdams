module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SectionQuotientIso
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.PointComparison
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SimplexPointComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.SingularCounitTriad

noncomputable section
universe u v w z

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

section Generic

variable {E : Type u} {B : Type v} {E' : Type w} {B' : Type z}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B']
  (p : C(E, B)) (p' : C(E', B')) (a : C(E, E')) (g : C(B, B'))
  (hsq : p'.comp a = g.comp p) (b : B) (b' : B') (hb : g b = b')

def strictMapAt : C(fiber p b, fiber p' b') :=
  ⟨fun x => ⟨a x.1, by
    change p' (a x.1) = b'
    exact (DFunLike.congr_fun hsq x.1).trans ((congrArg g x.2).trans hb)⟩, by fun_prop⟩

def derivedMapAt : C(hofib p b, hofib p' b') :=
  ⟨fun x => ⟨mappingPathMap a g hsq x.1, by
    change g (x.1.1.2 1) = b'
    rw [show x.1.1.2 1 = b from x.2, hb]⟩, by fun_prop⟩

theorem derivedMapAt_weak (ha : IsWeakHomotopyEquivalence a)
    (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (derivedMapAt p p' a g hsq b b' hb) := by
  subst b'
  exact (isCubicalWeakEquivalence_iff _).1
    (isCubicalWeakEquivalence_mappingPathFiberMap a g hsq
      ((isCubicalWeakEquivalence_iff _).2 ha) ((isCubicalWeakEquivalence_iff _).2 hg) b)

theorem strictToHofib_square :
    (derivedMapAt p p' a g hsq b b' hb).comp (strictToHofib p b) =
      (strictToHofib p' b').comp (strictMapAt p p' a g hsq b b' hb) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  change (a x.1, g.comp (ContinuousMap.const _ (p x.1))) =
    (a x.1, ContinuousMap.const _ (p' (a x.1)))
  apply Prod.ext
  · rfl
  · apply ContinuousMap.ext
    intro t
    exact (DFunLike.congr_fun hsq x.1).symm

theorem strictToHofib_transfer (ha : IsWeakHomotopyEquivalence a)
    (hg : IsWeakHomotopyEquivalence g)
    (hstrict : IsWeakHomotopyEquivalence (strictMapAt p p' a g hsq b b' hb))
    (hsource : IsWeakHomotopyEquivalence (strictToHofib p b)) :
    IsWeakHomotopyEquivalence (strictToHofib p' b') := by
  have h := (derivedMapAt_weak p p' a g hsq b b' hb ha hg).comp hsource
  rw [strictToHofib_square] at h
  exact (IsWeakHomotopyEquivalence.comp_iff_right hstrict).1 h

end Generic

open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SharpRetractive StableAdams.ArithmeticFractureSquare.SingularQuotient

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
  (y : SSet.toTop.obj ((X.sec m I).obj (zeroRS m)))

theorem actualComparison_square :
    (SSet.toTop.map (rQuotProj X d I U)).hom.comp (actualTotalComparison X d I U).hom =
      (sSetTopAdj.counit.app (SSet.toTop.obj ((X.sec m I).obj (zeroRS m)))).hom.comp
        (SSet.toTop.map (quotientProjection (singularDiagram (X.sec m I)) d I U)).hom := by
  exact congrArg TopCat.Hom.hom (actualTotalComparison_projection X d I U)

theorem actual_strict_to_mapping_path_weak
    (hkan : ∀ V : RS m, V.carrier ⊆ U.carrier →
      SSet.modelCategoryQuillen.J.rlp (rretr X I V)) :
    IsWeakHomotopyEquivalence
      (strictToHofib (SSet.toTop.map (rQuotProj X d I U)).hom y) := by
  let ys := RealizationPiZero.vertex (baseVertex (X.sec m I) y)
  refine strictToHofib_transfer
    (SSet.toTop.map (quotientProjection (singularDiagram (X.sec m I)) d I U)).hom
    (SSet.toTop.map (rQuotProj X d I U)).hom
    (actualTotalComparison X d I U).hom
    (sSetTopAdj.counit.app (SSet.toTop.obj ((X.sec m I).obj (zeroRS m)))).hom
    (actualComparison_square X d I U) ys y (counit_vertex _ y)
    (actualTotalComparison_weak X d I U)
    (KanQuillen.isWeakHomotopyEquivalence_counit _) ?_ ?_
  · exact pointStrictComparison_weak X d I U y
  · exact sharp_vertex_strictToHofib _ (baseVertex (X.sec m I) y)
      (singular_quotient_sharp (X.sec m I) d I U hkan)

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
