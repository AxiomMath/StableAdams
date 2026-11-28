module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ZeroSpaceUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PrimeUnit
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.Components

@[expose] public section

/-!
# The forward generator has literal unit q on both routes of the based square
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory Multiplicative
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private RankOneFrame from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private unaryPoint forward sphereLeft winding_forward from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
variable (frame : RankOneFrame p q)

private abbrev mark := unaryPoint p q hpq frame
private abbrev leftMark := sphereLeft p q hpq (mark p q hpq frame)
private abbrev forwardClass := FundamentalGroup.fromPath ⟦forward p q hpq frame⟧
private abbrev right := placGammaCylinderOmegaRankOneToLiteralMayRankOne p q hpq
private abbrev bottom := placRankOneSphereBarToLiteralOmegaRankOne p

variable {g : GK (rankOneFactors (singularLocalTwoSphere p) RankOneFractureZero.rankOne)}

/-- The actual left degree at the positive class determines all signed winding values. -/
theorem placCorrectedRankOneUnaryLeft_winding_unit_of_forward_unit
    (hForward : placRankOneSphereBarPiOneUnits p (leftMark p q hpq frame)
      (FundamentalGroup.map (sphereLeft p q hpq) (mark p q hpq frame)
        (forwardClass p q hpq frame)) = primeLocalUnit p q hpq)
    (a : FundamentalGroup _ (mark p q hpq frame)) :
    placRankOneSphereBarPiOneUnits p (leftMark p q hpq frame)
      (FundamentalGroup.map (sphereLeft p q hpq) (mark p q hpq frame) a) =
      primeLocalUnit p q hpq ^ (placCorrectedRankOneUnaryWinding p q hpq frame a).toAdd := by
  let w := placCorrectedRankOneUnaryWinding p q hpq frame
  let n := (w a).toAdd
  let v := forwardClass p q hpq frame
  let F := (placRankOneSphereBarPiOneUnits p (leftMark p q hpq frame)).toMonoidHom.comp
    (FundamentalGroup.map (sphereLeft p q hpq) (mark p q hpq frame))
  have hClass : v ^ n = a := by
    apply w.injective
    rw [map_zpow]
    change (placCorrectedRankOneUnaryWinding p q hpq frame (forwardClass p q hpq frame)) ^ n = _
    rw [winding_forward p q hpq frame]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one, n]
  change F a = primeLocalUnit p q hpq ^ n
  calc
    F a = F (v ^ n) := congrArg F hClass.symm
    _ = F v ^ n := map_zpow F v n
    _ = _ := congrArg (· ^ n) hForward

end StableAdams.PLocalStableAdamsConjecture
