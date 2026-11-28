module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1Units
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PrimeUnit
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.DegreePreserved
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.LabelDegree
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The same Adams label along the positive May stabilization. -/

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification StableAdams.RankOneFiberDegree

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "Y" => rankOneFactors X rankOne

/-- The literal unary Adams label followed by successive tensor-one maps. -/
def psiFrameLabel_stabilizedMayLabel (g : GK Y) (m : ℕ) : SM X (m+1) :=
  Nat.rec (motive := fun n => SM X (n+1))
    (mayF4RankOneLabel X rankOne g (show rankOne.val (Fin.succ (0 : Fin 1)) = 1 from rfl))
    (fun n a => selfEqTensorOneHom X (n+1) a) m

/-- At every positive rank, tensoring the original Adams label with the
unit label preserves its scalar coordinate. -/
theorem psiFrameLabel_stabilizedMayLabel_degree (hpq : p ≠ q) {g : GK Y}
    (hg : IsPsiFrameLabel p q hpq g) (m : ℕ) :
    originalMayPositiveLabelDegree p m (psiFrameLabel_stabilizedMayLabel p g m) =
      StableAdams.PLocalStableAdamsConjecture.primeLocalUnit p q hpq := by
  induction m with
  | zero => exact psiFrameLabel_mayRankOne_degree p q hpq hg
  | succ m ih =>
    exact (originalMayPositiveLabelDegree_stabilize p m (psiFrameLabel_stabilizedMayLabel p g m)).trans ih

local notation "labelVertex(" m "," a ")" =>
  vertex ((TopCat.toSSetObjEquiv (TopCat.of (SM X (m+1))) (op ⦋0⦌)).symm
    (ContinuousMap.const _ a))

/-- The same stabilized label gives a realized loop of unit coordinate
(q) at the actual monoid bar mark at every positive rank. -/
theorem psiFrameLabel_stabilizedMayBarLoop_units (hpq : p ≠ q) {g : GK Y}
    (hg : IsPsiFrameLabel p q hpq g) (m : ℕ) :
    originalMayPositiveBarPiOneUnits p m
      (unitFinEquiv _ (pathComponentsEquiv _ (ZerothHomotopy.mk
        (selfEqRankMonoidRealLoop X (m+1) (labelVertex(m, psiFrameLabel_stabilizedMayLabel p g m)))))) =
      StableAdams.PLocalStableAdamsConjecture.primeLocalUnit p q hpq := by
  refine (congrArg (originalMayPositiveBarPiOneUnits p m)
    (selfEqRankMonoidBarPiOneEquiv_mk X (m+1) (psiFrameLabel_stabilizedMayLabel p g m)).symm).trans ?_
  have h := psiFrameLabel_stabilizedMayLabel_degree p q hpq hg m
  simpa only [originalMayPositiveBarPiOneUnits, Equiv.trans_apply, Equiv.symm_apply_apply,
    originalMayPositiveLabelComponentsEquiv_mk] using h

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
