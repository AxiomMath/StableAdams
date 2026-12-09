module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.RealizedQuotient
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SectionQuotientIso
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SimplexPointComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SharpRetractive StableAdams.ArithmeticFractureSquare.SingularQuotient

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

variable {G : GradedGamma.{u}} (X : RigS G) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
  (y : SSet.toTop.obj ((X.sec m I).obj (zeroRS m)))

def pointStrictComparison :
    C(RealizedQuotientFibre (singularDiagram (X.sec m I)) d I U
      (RealizationPiZero.vertex (baseVertex (X.sec m I) y)),
      fiberTop (SSet.toTop.map (rQuotProj X d I U)) y) :=
  ⟨fun x => ⟨actualTotalComparison X d I U x.1, by
      have h := ConcreteCategory.congr_hom (actualTotalComparison_projection X d I U) x.1
      change SSet.toTop.map (rQuotProj X d I U) (actualTotalComparison X d I U x.1) =
        sSetTopAdj.counit.app _ (SSet.toTop.map
          (quotientProjection (singularDiagram (X.sec m I)) d I U) x.1) at h
      rw [x.2, counit_vertex] at h
      exact h⟩, by fun_prop⟩

theorem pointStrictComparison_val
    (x : RealizedQuotientFibre (singularDiagram (X.sec m I)) d I U
      (RealizationPiZero.vertex (baseVertex (X.sec m I) y))) :
    (pointStrictComparison X d I U y x).1 = actualTotalComparison X d I U x.1 := rfl

theorem pointStrictComparison_weak :
    IsWeakHomotopyEquivalence (pointStrictComparison X d I U y) := by
  obtain ⟨k, σ, b, hb, rfl⟩ := CompactFactor.exists_canon_point y
  exact actualStrictComparison_weak X d I U σ b hb

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
