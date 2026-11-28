module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitToZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitToZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitUnitCoordinate
public import StableAdams.RingTheory.Localization.AtPrime.IntUnitsMulAut
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.AdamsLabelExistence
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.RankUnitCoordinate

@[expose] public section

/-! Agreement of the full marked unit coordinates on the two literal May models. -/

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.RankOneFiberDegree

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000

namespace StableAdams.PLocalStableAdamsConjecture

open private barMark from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ZeroSpaceLoop
open private stabilized stableMark gradeMark chart gradeColimit_apply from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitToZeroSpace

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "D" => mayZeroSectionGammaGradeSeq X
local notation "R" => StableAdams.ArithmeticFractureSquare.PLocal.R p
local notation "F" => placRankOneSphereBarToLiteralGradeColimit p

private def fundamentalGroupBaseEq {A : Type*} [TopologicalSpace A] {a b : A}
    (h : a = b) : FundamentalGroup A a ≃* FundamentalGroup A b := by
  cases h
  exact MulEquiv.refl _

private theorem fundamentalGroupBaseEq_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {a : A} {b : B} (h : f a = b) (v : FundamentalGroup A a) :
    fundamentalGroupBaseEq h (FundamentalGroup.map f a v) = FundamentalGroup.mapOfEq f h v := by
  cases h
  exact (DFunLike.congr_fun
    (FundamentalGroup.mapOfEq_rfl f) v).symm

/-- The fixed colimit unit coordinate on ordinary fundamental groups, at
the actual image of the unary sphere-bar mark. -/
def placLiteralGradeColimitOrdinaryUnits :
    FundamentalGroup (stabilized p) (F (barMark p)) ≃* Rˣ :=
  (fundamentalGroupBaseEq (placRankOneSphereBarToLiteralGradeColimit_mark p)).trans
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans (originalMayLiteralGradeColimitPiOneUnits p))

/-- The forward unary Adams loop in the realized grade colimit has unit (q)
in the ordinary fundamental group at its actual image mark. -/
theorem placLiteralGradeColimitOrdinaryUnits_nativeAdams
    (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) {g : GK (rankOneFactors X rankOne)}
    (hg : IsPsiFrameLabel p q hpq g) :
    placLiteralGradeColimitOrdinaryUnits p
      (FundamentalGroup.map F (barMark p) (FundamentalGroup.fromPath ⟦placNativeAdamsBarLoop p g⟧)) =
      primeLocalUnit p q hpq := by
  let u := placNativeAdamsBarLoop p g
  let h := placRankOneSphereBarToLiteralGradeColimit_mark p
  let v := pathPost (rz (colimit.ι D 1)) (psiFrameLabel_literalGradeColimit_mark p 0)
    (pathPost (rz (chart p)) (y := gradeMark p) rfl u)
  have hv : pathPost F h u = v := by
    apply Path.ext
    funext t
    exact gradeColimit_apply p (u t)
  let a := unitFinEquiv (stableMark p)
    (pathComponentsEquiv (stableMark p) (ZerothHomotopy.mk v))
  have ha : HomotopyGroup.pi1MulEquivFundamentalGroup a =
      FundamentalGroup.fromPath ⟦v⟧ := rfl
  change originalMayLiteralGradeColimitPiOneUnits p
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
      (fundamentalGroupBaseEq h (FundamentalGroup.map F (barMark p)
        (FundamentalGroup.fromPath ⟦u⟧)))) = _
  rw [fundamentalGroupBaseEq_map, FundamentalGroup.mapOfEq_apply]
  change originalMayLiteralGradeColimitPiOneUnits p
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath ⟦pathPost F h u⟧)) = _
  rw [hv, ← ha, MulEquiv.symm_apply_apply]
  exact psiFrameLabel_literalGradeColimitPiOne_units p q hpq hg 0

/-- The stabilized May coordinate and the Q target coordinate agree on
every marked class through the comparison determined by the actual unary bar. -/
theorem placLiteralGradeColimitPiOneToLiteralOmega_units
    (u : FundamentalGroup (stabilized p) (F (barMark p))) :
    placLiteralMayRankOneOmegaPiOneUnits p (placRankOneSphereBarToLiteralOmegaRankOne p (barMark p))
      (placLiteralGradeColimitPiOneToLiteralOmega p u) = placLiteralGradeColimitOrdinaryUnits p u := by
  let A := placLiteralGradeColimitOrdinaryUnits p
  let B := (placLiteralGradeColimitPiOneToLiteralOmega p).trans
    (placLiteralMayRankOneOmegaPiOneUnits p (placRankOneSphereBarToLiteralOmegaRankOne p (barMark p)))
  let E := A.symm.trans B
  have hPrimes (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) : E (primeLocalUnit p q hpq) = primeLocalUnit p q hpq := by
    obtain ⟨g, hg, _⟩ := psiFrameLabel_exists_with_basedPi p q hpq
    let v := FundamentalGroup.map F (barMark p) (FundamentalGroup.fromPath ⟦placNativeAdamsBarLoop p g⟧)
    have hA : A v = primeLocalUnit p q hpq := placLiteralGradeColimitOrdinaryUnits_nativeAdams p q hpq hg
    have hB : B v = primeLocalUnit p q hpq := placLiteralGradeColimitPiOneToLiteralOmega_nativeUnits p q hpq hg
    change B (A.symm (primeLocalUnit p q hpq)) = primeLocalUnit p q hpq
    exact (congrArg (fun w => B (A.symm w)) hA.symm).trans
      ((congrArg B (A.symm_apply_apply v)).trans hB)
  have hE := localUnitMulAut_eq_refl_of_primes p E hPrimes
  have hu := DFunLike.congr_fun hE (A u)
  change B (A.symm (A u)) = A u at hu
  exact (congrArg B (A.symm_apply_apply u)).symm.trans hu

end StableAdams.PLocalStableAdamsConjecture
