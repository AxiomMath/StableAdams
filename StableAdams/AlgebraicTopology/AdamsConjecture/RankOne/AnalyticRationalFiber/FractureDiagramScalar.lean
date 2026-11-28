module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.AdamsScalar
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.AdamsScalar
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.TotalClassDetection
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.TopHomology
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFunctor

@[expose] public section

/-!
# The rational analytic fibre scalar in the actual diagram

The marked GL comparison supplies the top homology line. A nonzero
class from the inserted sphere then gives a scalar at the fixed mark,
and Serre continuation carries it to every rational anchor.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace StableAdams.RankOneFiberDegree

open private analyticUnarySection analyticUnaryProj analyticUnaryVertex analyticUnaryPower from
  StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
open private analyticUnaryRationalPower_square analyticUnaryRationalPower_fixed from
  StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.AdamsScalar

private abbrev markedAnalyticRationalVertex (m : ℕ) :=
  rationalSourcePoint _ (analyticUnaryVertex m)

private def markedAnalyticRationalFibreLine (m : ℕ) :
    homotopyFibreHomology Qu.{1} (2 * (m + 1))
        (rationalSourceRealization.map (analyticUnaryProj m)).hom (markedAnalyticRationalVertex m) ≅
      QMod.{1} := by
  let a := ((anToRealU mark0 analyticBaseVertex).φ 1 (positiveAnalyticUnaryGrade m) (zeroRS 1))
  let zS := rationalSourceRealization.map a (markedAnalyticRationalVertex m)
  let zEN := rationalSourcePoint _ (topENVtx analyticBaseVertex 1 (positiveAnalyticUnaryGrade m) (zeroRS 1))
  let : SimplyConnectedSpace
      (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex).X.sec 1 (positiveAnalyticUnaryGrade m)).obj
        (zeroRS 1))) :=
    sc_topSec analyticBaseVertex (positiveAnalyticUnaryGrade m) (positiveAnalyticUnaryGrade_ne_zero m) (zeroRS 1)
  let b := Classical.choice (inferInstance : Nonempty
    (SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex).X.sec 1 (positiveAnalyticUnaryGrade m)).obj
      (zeroRS 1))))
  let w := rationalSourcePoint _ (TopCat.toSSetObj₀Equiv.symm b)
  let compare := positiveAnalyticUnaryRationalFibreHomologyIso mark0 analyticBaseVertex analyticBaseVertex analyticBaseVertex zWeak_singularAnalyticRealization_id m
  let compareAtAnalytic := compare (markedAnalyticRationalVertex m)
  let compareAtSN := compareAtAnalytic zS
  let compareAtEN := compareAtSN zEN
  let compareAtRational := compareAtEN w
  exact compareAtRational b

/-- The actual marked rational fibre has the entire top scalar if the
marked class in the raw analytic total space is nonzero. -/
theorem positiveAnalyticUnaryRationalFibrePower_scalar_of_nonzero_total (m q : ℕ) (hq : 0 < q)
    (h : nH Qu.{1} (2 * (m + 1)) (positiveAnalyticUnaryInclRigSU m) ≠ 0) :
    nH Qu.{1} (2 * (m + 1))
        (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibrePower m q hq))) =
      q ^ (m + 1) • 𝟙 _ :=
  positiveAnalyticUnaryRationalFibrePower_scalar_of_total m q hq h
    ((markedAnalyticRationalFibreLine m).toLinearEquiv.finrank_eq.trans (Module.finrank_self _))

private theorem markedAnalyticRationalBase_simplyConnected (m : ℕ) :
    SimplyConnectedSpace
      (((rationalDiagramFunctor (RS 1)).obj (analyticUnarySection m)).obj (zeroRS 1)) :=
  analyticRationalSection_simplyConnected mark0 analyticBaseVertex analyticBaseVertex analyticBaseVertex zWeak_singularAnalyticRealization_id
    1 (positiveAnalyticUnaryGrade m) (zeroRS 1)

end StableAdams.RankOneFiberDegree
