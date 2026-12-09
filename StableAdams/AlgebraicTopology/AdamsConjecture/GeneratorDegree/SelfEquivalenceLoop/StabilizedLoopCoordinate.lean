module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizedLabelDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.FundamentalGroupStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The actual positive Adams loops and their literal May grade images. -/

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.SectionedFibrationClassification.CBar StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.RankOneFiberDegree

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "Y" => rankOneFactors X rankOne
local notation "barMark(" m ")" => positiveBasepoint (SM X (m+1)) kcont_mul_seq
local notation "labelVertex(" m "," a ")" =>
  vertex ((TopCat.toSSetObjEquiv (TopCat.of (SM X (m+1))) (op ⦋0⦌)).symm
    (ContinuousMap.const _ a))
local notation "barLoop(" m "," g ")" =>
  selfEqRankMonoidRealLoop X (m+1) (labelVertex(m, psiFrameLabel_stabilizedMayLabel p g m))
local notation "gradeChart(" m ")" => mayZeroSectionGammaRankMonoidBarIso X (m+1)

private abbrev loopClass {Z : Type 1} [TopologicalSpace Z] {z : Z} (u : Path z z) :
    HomotopyGroup (Fin 1) Z z := unitFinEquiv z (pathComponentsEquiv z (ZerothHomotopy.mk u))

/-- The realized Adams loop retains its unit coordinate in the original
positive May grade under the literal bar isomorphism. -/
theorem psiFrameLabel_stabilizedLiteralGradeLoop_units (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)
    {g : GK Y} (hg : IsPsiFrameLabel p q hpq g) (m : ℕ) :
    originalMayLiteralPositiveGradePiOneUnits p m
      (loopClass (pathPost (rz (gradeChart(m)).hom)
        (y := originalMayLiteralPositiveGradeMark p m) rfl (barLoop(m, g)))) =
      StableAdams.PLocalStableAdamsConjecture.primeLocalUnit p q hpq := by
  let f := rz (gradeChart(m)).hom
  let mark := originalMayLiteralPositiveGradeMark p m
  have hf : f (barMark(m)) = mark := rfl
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso (gradeChart(m)))
  let E := Equiv.ofBijective (basedHomotopyGroupMap (N := Fin 1) f hf)
    (bijective_basedHomotopyGroupMap _ _ ((IsWeakHomotopyEquivalence.of_homeomorph e).2 0 _))
  let u := barLoop(m, g)
  have hn : E (loopClass u) = loopClass (pathPost f hf u) :=
    ((congrArg (unitFinEquiv mark) (pathComponentsEquiv_natural f hf (ZerothHomotopy.mk u))).trans
      (unitFinEquiv_natural f hf _)).symm
  change originalMayLiteralPositiveGradePiOneUnits p m (loopClass (pathPost f hf u)) = _
  rw [← hn]
  change originalMayPositiveBarPiOneUnits p m (E.symm (E (loopClass u))) = _
  rw [Equiv.symm_apply_apply]
  exact psiFrameLabel_stabilizedMayBarLoop_units p q hpq hg m

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
