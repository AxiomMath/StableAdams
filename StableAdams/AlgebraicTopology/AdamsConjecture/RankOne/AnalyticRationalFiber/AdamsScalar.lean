module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.ConstantPathInclusion.FixedPointScalar
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.IdentityVertex
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.FiberInclusion
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.SphereDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.FracturePullback
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalCompletionUnit
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.AdamsHomologyScalar
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.UniverseLiftRealization
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.ScalarBaseChange
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.NormalizedHomologyIso

@[expose] public section

/-!
# The Adams degree on the rational analytic fibre insertion

Rational completion of the simply connected source sphere preserves its
top rational homology. The marked insertion carries that scalar to the
actual rational-source homotopy fibre.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SuspendedPowerMapDegree

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

namespace StableAdams.RankOneFiberDegree

open private analyticUnaryProj analyticUnaryVertex analyticUnarySphereVertex analyticUnaryPower
  analyticUnaryPower_square analyticUnaryPower_fixed from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion

private theorem analyticSpherePower_rat (m q : ℕ) :
    nH ℚ (2 * (m + 1)) (diagSingMap (powTopSK q (m + 1))) = q ^ (m + 1) • 𝟙 _ := by
  let d := 2 * (m + 1)
  let c := q ^ (m + 1)
  let f := diagSingMap (powTopSK q (m + 1))
  let g := TopCat.toSSet.map (TopCat.ofHom (kmap (powTopSK q (m + 1))))
  let i := positiveAnalyticSphereMayComparison m
  let e := weakNormalizedHomologyIso ℚ d i (positiveAnalyticSphereMayComparison_weak m)
  have hZ : SSet.homologyMap g (ModuleCat.of ℤ ℤ) d = c • 𝟙 _ :=
    ConcreteCategory.hom_ext _ _ (powTopSK_krealization_homology m q)
  have hg : nH ℚ d g = c • 𝟙 _ :=
    normalized_homology_scalar ℚ g d c (homology_flat_scalar ℚ g d c hZ)
  change nH ℚ d f = c • 𝟙 _
  apply (cancel_mono e.hom).mp
  change nH ℚ d f ≫ nH ℚ d i = (c • 𝟙 _) ≫ nH ℚ d i
  rw [← nH_comp, positiveAnalyticSphereMayComparison_power, nH_comp, hg,
    Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- The top scalar on the actual rational-source realization of the
literal positive unary sphere. -/
theorem positiveAnalyticSphereRawPowerU_rationalized (m q : ℕ) :
    nH (ULift.{1} ℚ) (2 * (m + 1))
        (TopCat.toSSet.map (rationalSourceRealization.map (positiveAnalyticSphereRawPowerU m q))) =
      q ^ (m + 1) • 𝟙 _ := by
  let K := positiveAnalyticSphereRawU m
  let f := positiveAnalyticSphereRawPowerU m q
  let d := 2 * (m + 1)
  let c := q ^ (m + 1)
  let := analyticPositiveSphereUPt_simplyConnected m
  let : SimplyConnectedSpace (SSet.toTop.obj K) :=
    PlTop.sc_of_weq_rev (positiveAnalyticSphereMayRealU m).hom (positiveAnalyticSphereMayRealU_weak m)
  have hgood := isRatGood_of_simplyConnected_realization K (analyticUnarySphereVertex m)
  have hf : nH (ULift.{1} ℚ) d f = c • 𝟙 _ :=
    nH_ulift_ratHom_nsmul _ _ _ (analyticSpherePower_rat m q)
  have hrat := nH_ratCompletionMap_nsmul f d c hgood hf
  have hreal := nH_singRealMap_nsmul _ d c hrat
  exact nH_singRealMap_nsmul _ d c hreal

private theorem analyticUnaryRationalPower_square (m q : ℕ) (hq : 0 < q) :
    (rationalSourceRealization.map (analyticUnaryProj m)).hom.comp
      (rationalSourceRealization.map ((analyticUnaryPower m q hq).app rankOneSupport)).hom =
    (rationalSourceRealization.map ((analyticUnaryPower m q hq).app (zeroRS 1))).hom.comp
      (rationalSourceRealization.map (analyticUnaryProj m)).hom := by
  have h := congrArg rationalSourceRealization.map (analyticUnaryPower_square m q hq)
  simp only [Functor.map_comp] at h
  exact congrArg TopCat.Hom.hom h

private theorem analyticUnaryRationalPower_fixed (m q : ℕ) (hq : 0 < q) :
    rationalSourceRealization.map ((analyticUnaryPower m q hq).app (zeroRS 1))
      (rationalSourcePoint _ (analyticUnaryVertex m)) =
        rationalSourcePoint _ (analyticUnaryVertex m) :=
  (rationalSourcePoint_natural _ _).trans (congrArg (rationalSourcePoint _)
    (analyticUnaryPower_fixed m q hq))

/-- The constant-path insertion into the literal rational analytic homotopy fibre. -/
def positiveAnalyticUnaryRationalFibreIncl (m : ℕ) :=
  rationalSourceFibreInclusion (positiveAnalyticUnaryInclRigSU m) (analyticUnaryProj m)
    (analyticUnaryVertex m) (positiveAnalyticUnaryInclRigSU_lower m)

/-- Adams on the rational analytic fibre at its fixed marked vertex. -/
def positiveAnalyticUnaryRationalFibrePower (m q : ℕ) (hq : 0 < q) :=
  fixedHomotopyFibreMap
    (rationalSourceRealization.map ((analyticUnaryPower m q hq).app rankOneSupport)).hom
    (rationalSourceRealization.map ((analyticUnaryPower m q hq).app (zeroRS 1))).hom
    (analyticUnaryRationalPower_square m q hq) (analyticUnaryRationalPower_fixed m q hq)

/-- In top rational homology the literal Adams power has the stated scalar
on the insertion into the analytic rational-source fibre. -/
theorem positiveAnalyticUnaryRationalFibreIncl_scalar (m q : ℕ) (hq : 0 < q) :
    nH (ULift.{1} ℚ) (2 * (m + 1))
        (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibreIncl m))) ≫
      nH (ULift.{1} ℚ) (2 * (m + 1))
        (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibrePower m q hq))) =
    q ^ (m + 1) • nH (ULift.{1} ℚ) (2 * (m + 1))
      (TopCat.toSSet.map (TopCat.ofHom (positiveAnalyticUnaryRationalFibreIncl m))) := by
  have hj : (rationalSourceRealization.map ((analyticUnaryPower m q hq).app rankOneSupport)).hom.comp
      (rationalSourceRealization.map (positiveAnalyticUnaryInclRigSU m)).hom =
    (rationalSourceRealization.map (positiveAnalyticUnaryInclRigSU m)).hom.comp
      (rationalSourceRealization.map (positiveAnalyticSphereRawPowerU m q)).hom := by
    have h := congrArg rationalSourceRealization.map (positiveAnalyticUnaryInclRigSU_psi m q hq)
    simp only [Functor.map_comp] at h
    exact congrArg TopCat.Hom.hom h
  exact constantFibreInclusion_fixedScalar _ _ _
    (rationalSourceRealization.map (positiveAnalyticUnaryInclRigSU m)).hom
    (rationalSourceRealization.map (analyticUnaryProj m)).hom
    (rationalSourceRealization.map (positiveAnalyticSphereRawPowerU m q)).hom
    (rationalSourceRealization.map ((analyticUnaryPower m q hq).app rankOneSupport)).hom
    (rationalSourceRealization.map ((analyticUnaryPower m q hq).app (zeroRS 1))).hom
    (rationalSourcePoint _ (analyticUnaryVertex m))
    (rationalSource_zero_of_const _ _ _ (positiveAnalyticUnaryInclRigSU_lower m))
    hj (analyticUnaryRationalPower_square m q hq) (analyticUnaryRationalPower_fixed m q hq)
    (positiveAnalyticSphereRawPowerU_rationalized m q)

end StableAdams.RankOneFiberDegree
