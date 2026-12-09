module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitToZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.WindingPower
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.BarEdgeClass

@[expose] public section

/-! The physical torus loop through the ordinary lower map into May stabilization. -/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.RankOneFiberDegree StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private RankOneFrame from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private frameVertex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
open private torusVertex unaryPoint sphereLeft chosenClosing forward from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
open private unaryAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private barMark from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
open private stabilized from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitToZeroSpace

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option quotPrecheck false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "P" => placCorrectedRankOneUnaryIntervalTorusMap p q hpq
local notation "L" => sphereLeft p q hpq
local notation "G" => placRankOneSphereBarToLiteralGradeColimit p
local notation "A" => unaryAdams p q hpq
local notation "X" => singularLocalTwoSphere p

private theorem grade_units_at_mark (x : _) (h : x = barMark p)
    (u : FundamentalGroup _ x) :
    placRankOneSphereBarPiOneUnits p x u =
      placLiteralGradeColimitOrdinaryUnits p (FundamentalGroup.mapOfEq G (congrArg G h) u) := by
  subst x
  rw [FundamentalGroup.mapOfEq_rfl]
  refine (congrArg (placLiteralMayRankOneOmegaPiOneUnits p
    (placRankOneSphereBarToLiteralOmegaRankOne p (barMark p)))
    (placLiteralGradeColimitPiOneToLiteralOmega_map p u).symm).trans ?_
  exact placLiteralGradeColimitPiOneToLiteralOmega_units p (FundamentalGroup.map G (barMark p) u)

variable (frame : RankOneFrame p q)
local notation "z" => frameVertex p q hpq frame
local notation "x₀" => torusVertex p q hpq frame
local notation "y" => unaryPoint p q hpq frame

private abbrev leftMark := placCorrectedRankOneUnaryLeft_mark_eq_nativeAdamsBarMark p q hpq frame

private abbrev gradeRoute := (G).comp ((L).comp P)

private theorem grade_mark : (gradeRoute p q hpq) x₀ = G (barMark p) :=
  (congrArg ((G).comp L) (placCorrectedRankOneUnaryIntervalTorusMap_vertex p q hpq z)).trans
    (congrArg G (leftMark p q hpq frame))

private theorem grade_forward_map (c : Path (A z) z) :
    FundamentalGroup.mapOfEq (gradeRoute p q hpq) (grade_mark p q hpq frame)
        (FundamentalGroup.fromPath ⟦loop A z c⟧) =
      FundamentalGroup.map G (barMark p)
        (FundamentalGroup.mapOfEq L (leftMark p q hpq frame)
          (FundamentalGroup.fromPath ⟦placCorrectedRankOneUnaryForwardLoop p q hpq z c⟧)) := by
  let a := FundamentalGroup.fromPath ⟦loop A z c⟧
  let h := leftMark p q hpq frame
  let hP := placCorrectedRankOneUnaryIntervalTorusMap_vertex p q hpq z
  let v := FundamentalGroup.fromPath ⟦placCorrectedRankOneUnaryForwardLoop p q hpq z c⟧
  have hv : FundamentalGroup.mapOfEq P hP a = v := by
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  have hL : ((L).comp P) x₀ = barMark p := (congrArg L hP).trans h
  have hc := FundamentalGroup.mapOfEq_comp L P hP h a
  change FundamentalGroup.mapOfEq L h (FundamentalGroup.mapOfEq P hP a) =
    FundamentalGroup.mapOfEq ((L).comp P) hL a at hc
  have hd := FundamentalGroup.mapOfEq_comp
    G ((L).comp P) hL rfl a
  rw [FundamentalGroup.mapOfEq_rfl] at hd
  change FundamentalGroup.map G (barMark p) (FundamentalGroup.mapOfEq ((L).comp P) hL a) =
    FundamentalGroup.mapOfEq (gradeRoute p q hpq) (grade_mark p q hpq frame) a at hd
  rw [← hd, ← hc, hv]

/-- The actual lower arrow into the grade colimit reads q on the physical
forward loop, for any closing path at the selected frame. -/
theorem placCorrectedRankOneTorusForwardLoop_literalGradeColimit_q
    {g : GK (rankOneFactors X rankOne)} (hg : IsPsiFrameLabel p q hpq g)
    (c : Path (A z) z) :
    placLiteralGradeColimitOrdinaryUnits p
      (FundamentalGroup.mapOfEq (gradeRoute p q hpq) (grade_mark p q hpq frame)
        (FundamentalGroup.fromPath ⟦loop A z c⟧)) = primeLocalUnit p q hpq := by
  rw [grade_forward_map p q hpq frame c,
    placCorrectedRankOneUnaryLeftForward_eq_nativeAdamsBarLoop_at_label p q hpq frame c hg]
  exact placLiteralGradeColimitOrdinaryUnits_nativeAdams p q hpq hg

/-- Signed winding extends the positive unit obtained through the actual
graded May stabilization. -/
theorem placCorrectedRankOneUnaryLeft_winding_unit_viaGradeColimit
    {g : GK (rankOneFactors X rankOne)} (hg : IsPsiFrameLabel p q hpq g)
    (a : FundamentalGroup _ y) :
    placRankOneSphereBarPiOneUnits p (L y) (FundamentalGroup.map L y a) =
      primeLocalUnit p q hpq ^ (placCorrectedRankOneUnaryWinding p q hpq frame a).toAdd := by
  apply placCorrectedRankOneUnaryLeft_winding_unit_of_forward_unit p q hpq frame _ a
  let h := leftMark p q hpq frame
  let c := chosenClosing p q hpq frame
  let v := FundamentalGroup.fromPath ⟦forward p q hpq frame⟧
  have hu := grade_units_at_mark p (L y) h (FundamentalGroup.map L y v)
  have hMove (t : FundamentalGroup _ y) :
      FundamentalGroup.mapOfEq G (congrArg G h) (FundamentalGroup.map L y t) =
        FundamentalGroup.map G (barMark p) (FundamentalGroup.mapOfEq L h t) := by
    have h₁ := FundamentalGroup.mapOfEq_comp
      G L rfl (congrArg G h) t
    rw [FundamentalGroup.mapOfEq_rfl] at h₁
    have h₂ := FundamentalGroup.mapOfEq_comp G L h rfl t
    rw [FundamentalGroup.mapOfEq_rfl] at h₂
    exact h₁.trans h₂.symm
  change placRankOneSphereBarPiOneUnits p (L y) (FundamentalGroup.map L y v) = _
  rw [hu, hMove, ← grade_forward_map p q hpq frame c]
  exact placCorrectedRankOneTorusForwardLoop_literalGradeColimit_q p q hpq frame hg c

end StableAdams.PLocalStableAdamsConjecture
