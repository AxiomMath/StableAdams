module

import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacementZeroSection
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.ConstantPathInclusion.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.IdentityVertex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Adams scalar on the inserted positive unary geometric fibre

The Adams power gives an endomorphism of the actual mapping-path fibre at
its fixed identity vertex. The raw sphere enters by constant paths.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

namespace StableAdams.RankOneFiberDegree

private abbrev analyticUnarySection (m : ℕ) :=
  rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)

private abbrev analyticUnaryProj (m : ℕ) :=
  (analyticUnarySection m).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le 1 rankOneSupport))

private abbrev analyticUnaryVertex (m : ℕ) :=
  analyticSphereZeroVertexU 1 (positiveAnalyticUnaryGrade m) (positiveAnalyticUnaryGrade_ne_zero m)

private def analyticUnarySphereVertex (m : ℕ) : (positiveAnalyticSphereRawU m) _⦋0⦌ :=
  ULift.up ((TopCat.toSSetObjEquiv ((sphTop (m + 1)).obj (op ⦋0⦌)) (op ⦋0⦌)).symm
    (ContinuousMap.const _ (PSN.ptAn (m + 1) (op ⦋0⦌))))

private def analyticUnaryPower (m q : ℕ) (hq : 0 < q) :
    analyticUnarySection m ⟶ analyticUnarySection m :=
  secNat (psiAnRigSU q hq) 1 (positiveAnalyticUnaryGrade m)

private theorem analyticUnaryPower_square (m q : ℕ) (hq : 0 < q) :
    (analyticUnaryPower m q hq).app rankOneSupport ≫ analyticUnaryProj m =
      analyticUnaryProj m ≫ (analyticUnaryPower m q hq).app (zeroRS 1) :=
  ((analyticUnaryPower m q hq).naturality (StableAdams.SectionedFibrationClassification.RigidSubset.retr
    (zeroRS_le 1 rankOneSupport))).symm

private theorem analyticUnaryPower_fixed (m q : ℕ) (hq : 0 < q) :
    ((analyticUnaryPower m q hq).app (zeroRS 1)).app (op ⦋0⦌) (analyticUnaryVertex m) =
      analyticUnaryVertex m := by
  exact constantInclusion_base_natural
    (positiveAnalyticUnaryInclRigSU m) (analyticUnaryProj m)
    (positiveAnalyticUnaryInclRigSU m) (analyticUnaryProj m)
    (positiveAnalyticSphereRawPowerU m q) ((analyticUnaryPower m q hq).app rankOneSupport)
    ((analyticUnaryPower m q hq).app (zeroRS 1)) (analyticUnaryVertex m) (analyticUnaryVertex m)
    (positiveAnalyticUnaryInclRigSU_lower m) (positiveAnalyticUnaryInclRigSU_lower m)
    (positiveAnalyticUnaryInclRigSU_psi m q hq).symm (analyticUnaryPower_square m q hq)
    (analyticUnarySphereVertex m)

variable (p : ℕ) [Fact p.Prime]

end StableAdams.RankOneFiberDegree
