module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.UniverseLift
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree of the realized raw analytic sphere power

The realized May leg followed by the singular counit compares the
literal diagonally singular sphere with the compact realization.
-/

open CategoryTheory Simplicial StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.RankOneFiberDegree

/-- The map from the realized lifted diagonal singular sphere to the
literal lift of the compact analytic sphere. -/
def positiveAnalyticSphereMayRealU (m : ℕ) :
    SSet.toTop.obj (positiveAnalyticSphereRawU m) ⟶
      TopCat.of (analyticPositiveSphereUPt m).carrier :=
  SSet.toTop.map (positiveAnalyticSphereMayU m) ≫ sSetTopAdj.counit.app _

theorem positiveAnalyticSphereMayRealU_weak (m : ℕ) :
    IsCubicalWeakEquivalence (positiveAnalyticSphereMayRealU m).hom :=
  (SingularCounitTriad.isCubicalWeakEquivalence_counit _).comp
    (weq_real _ (positiveAnalyticSphereMayU_weak m))

end StableAdams.RankOneFiberDegree
