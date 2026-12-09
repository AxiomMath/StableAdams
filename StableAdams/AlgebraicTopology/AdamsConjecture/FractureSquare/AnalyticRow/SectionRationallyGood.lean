module

import all StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalCompletionUnit
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.Good
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.UncompletedAnalyticSource
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.AllGrades

@[expose] public section
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree
open private hasVertex_ratGood_iff_of_weak hasVertex_ratGood_iff_of_rigWeak from
  StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalCompletionUnit
set_option maxHeartbeats 3000000 in
/-- The actual raw analytic section is rationally good in every grade.
The rational comparison with GL supplies goodness for the normalizer
section. -/
private theorem analyticSection_ratGood_vertex (n : ℕ) (J : Vec n) (S : RS n) :
    Nonempty (((rigSObjAnU.X.sec n J).obj S) _⦋0⦌) ∧
      IsRatGood ((rigSObjAnU.X.sec n J).obj S) := by
  let t := (tauTop analyticBaseVertex analyticBaseVertex n J).app S
  let x := topENVtx analyticBaseVertex n J S
  let _ : SimplyConnectedSpace (SSet.toTop.obj ((GU (WtopGL n J) (J = zv (FinPt.of n))).obj S)) :=
    DiskSphere.sc_topGL_all J S (t.app _ x)
  have hg := isRatGood_of_simplyConnected_realization _ (t.app _ x)
  have hEN := (isRatGood_iff_of_isRatHomologyEquiv t x
    (DiskSphere.ratTauTop_all J analyticBaseVertex analyticBaseVertex S x)).2 hg
  let z := rigZ (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex analyticBaseVertex
  have hRow := (hasVertex_ratGood_iff_of_weak (z.φ n J S)
    (isEquiv_rigZ zWeak_singularAnalyticRealization_id analyticBaseVertex analyticBaseVertex n J S)).1 ⟨⟨x⟩, hEN⟩
  let a := anToRealU mark0 analyticBaseVertex
  have hAn := (hasVertex_ratGood_iff_of_weak (a.φ n J S)
    (isEquiv_anToRealU mark0 analyticBaseVertex rigGeom_SN n J S)).2 hRow
  exact hAn

/-- The actual raw analytic section is rationally good in every grade. -/
theorem analyticSection_ratGood (n : ℕ) (J : Vec n) (S : RS n) :
    IsRatGood ((rigSObjAnU.X.sec n J).obj S) :=
  (analyticSection_ratGood_vertex n J S).2

end StableAdams.RankOneFiberDegree
