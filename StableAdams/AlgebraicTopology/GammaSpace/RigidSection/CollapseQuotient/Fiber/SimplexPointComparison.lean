module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.RealizedQuotient
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.FiberCollapseComparison
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SectionQuotientIso
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.NDR StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SharpRetractive
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.ArithmeticFractureSquare.SingularQuotient
open StableAdams.ArithmeticFractureSquare.SlicedFibre StableAdams.ArithmeticFractureSquare.SlicedSubcomplex

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

theorem counit_vertex (T : TopCat.{u}) (b : T) :
    sSetTopAdj.counit.app T
      (RealizationPiZero.vertex (TopCat.toSSetObj₀Equiv.symm b)) = b := by
  have h := congrArg (fun f : TopCat.toSSet.obj T ⟶ TopCat.toSSet.obj T =>
    f.app _ (TopCat.toSSetObj₀Equiv.symm b)) (sSetTopAdj.right_triangle_components T)
  have h' := congrArg TopCat.toSSetObj₀Equiv h
  change sSetTopAdj.counit.app T
    (RealizationPiZero.vertex (TopCat.toSSetObj₀Equiv.symm b)) =
      TopCat.toSSetObj₀Equiv (TopCat.toSSetObj₀Equiv.symm b) at h'
  exact h'.trans (Equiv.apply_symm_apply _ _)

variable {G : GradedGamma.{u}} (X : RigS G) {m n k : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
  (σ : ((X.sec m I).obj (zeroRS m)).nonDegenerate k)
  (b : stdSimplex ℝ (Fin (k + 1))) (hb : ∀ j, 0 < b j)

abbrev ActualSingularFibre :=
  RealizedQuotientFibre (singularDiagram (X.sec m I)) d I U
    (RealizationPiZero.vertex (baseVertex (X.sec m I) (RealizationPiZero.simplex σ.1 b)))

def actualStrictComparison :
    C(ActualSingularFibre X d I U σ b, ActualFibre (rQuotProj X d I U) σ b) :=
  ⟨fun x => ⟨actualTotalComparison X d I U x.1, by
      have h := ConcreteCategory.congr_hom (actualTotalComparison_projection X d I U) x.1
      change SSet.toTop.map (rQuotProj X d I U) (actualTotalComparison X d I U x.1) =
        sSetTopAdj.counit.app _ (SSet.toTop.map
          (quotientProjection (singularDiagram (X.sec m I)) d I U) x.1) at h
      rw [x.2, counit_vertex] at h
      exact h⟩, by fun_prop⟩

theorem actualStrictComparison_val (x : ActualSingularFibre X d I U σ b) :
    (actualStrictComparison X d I U σ b x).1 = actualTotalComparison X d I U x.1 := rfl

def actualSourceHomeo :
    pushP (collapseAttach
      (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (ActualFibre (rretr X I U) σ b))))
      (sourceUnion (TopCat.of (ActualFibre (rretr X I U) σ b))
        (collapseIdx d I U) (fun c => carrier (rretr X I U) σ b (piece (X.sec m I) U c)))) ≃ₜ
      ActualSingularFibre X d I U σ b :=
  singularQuotientSourceHomeo (X.sec m I) d I U (RealizationPiZero.simplex σ.1 b)

theorem actualStrictComparison_source
    (x : pushP (collapseAttach
      (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (ActualFibre (rretr X I U) σ b))))
      (sourceUnion (TopCat.of (ActualFibre (rretr X I U) σ b))
        (collapseIdx d I U) (fun c => carrier (rretr X I U) σ b (piece (X.sec m I) U c))))) :
    actualStrictComparison X d I U σ b (actualSourceHomeo X d I U σ b x) =
      actualFibreCollapseComparison X d I U σ b hb x := by
  apply Subtype.ext
  induction x using Pushout.ind with
  | hB x =>
    rw [actualStrictComparison_val, actualFibreCollapseComparison_left]
    have hx : (actualSourceHomeo X d I U σ b (Pushout.inB _ x)).1 =
        SSet.toTop.map (quotientMap (singularDiagram (X.sec m I)) d I U)
          (SSet.toTop.map (TopCat.toSSet.map
            (fiberTopι (SSet.toTop.map (projection (X.sec m I) U))
              (RealizationPiZero.simplex σ.1 b))) x) :=
      singularQuotientSourceHomeo_left (X.sec m I) d I U (RealizationPiZero.simplex σ.1 b) x
    rw [hx]
    have h := ConcreteCategory.congr_hom (actualTotalComparison_quotientMap X d I U)
      (SSet.toTop.map (TopCat.toSSet.map
        (fiberTopι (SSet.toTop.map (projection (X.sec m I) U))
          (RealizationPiZero.simplex σ.1 b))) x)
    change actualTotalComparison X d I U (SSet.toTop.map
      (quotientMap (singularDiagram (X.sec m I)) d I U) _) = _ at h
    rw [h]
    change SSet.toTop.map (rQuotMap X d I U)
      (sSetTopAdj.counit.app _ (SSet.toTop.map (TopCat.toSSet.map
        (fiberTopι (SSet.toTop.map (projection (X.sec m I) U))
          (RealizationPiZero.simplex σ.1 b))) x)) = _
    congr 1
    exact ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality
      (fiberTopι (SSet.toTop.map (projection (X.sec m I) U))
        (RealizationPiZero.simplex σ.1 b))) x
  | hX x =>
    cases x
    rw [actualStrictComparison_val, actualFibreCollapseComparison_point]
    change actualTotalComparison X d I U
      (singularQuotientSourceHomeo (X.sec m I) d I U
        (RealizationPiZero.simplex σ.1 b) (Pushout.inX _ PUnit.unit)).1 = _
    rw [singularQuotientSourceHomeo_point]
    have h := ConcreteCategory.congr_hom (actualTotalComparison_section X d I U)
      (RealizationPiZero.vertex (baseVertex (X.sec m I) (RealizationPiZero.simplex σ.1 b)))
    change actualTotalComparison X d I U (SSet.toTop.map
      (quotientSection (singularDiagram (X.sec m I)) d I U) _) = _ at h
    rw [h]
    change SSet.toTop.map (rQuotSec X d I U)
      (sSetTopAdj.counit.app _ (RealizationPiZero.vertex
        (TopCat.toSSetObj₀Equiv.symm (RealizationPiZero.simplex σ.1 b)))) = _
    rw [counit_vertex]

include hb in
theorem actualStrictComparison_weak :
    IsWeakHomotopyEquivalence (actualStrictComparison X d I U σ b) := by
  refine isWeak_of_homeo_square (actualSourceHomeo X d I U σ b)
    (Homeomorph.refl (ActualFibre (rQuotProj X d I U) σ b))
    (φ := actualFibreCollapseComparison X d I U σ b hb) ?_
    (actualFibreCollapseComparison_weak X d I U σ b hb)
  exact actualStrictComparison_source X d I U σ b hb

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
