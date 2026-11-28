module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.Gradewise
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.ClassifyingMap
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Hypotheses
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict May classifier at level one

Kitchloo, proof of Theorem 5.12: `J(1)` "classifies the
localization of the underlying (even dimensional) spherical fibration of a complex vector bundle
obtained by taking the one-point compactification of the fibers".

For a source `A`, a pointed simplicial set `X` and a grade `J : Vec 1`:

* `zeroMayClassifierGrade_eq_frameJ`: the grade-`J` summand `zeroMayClassifierGrade (RF.obj A) X J`
  of the strict May classifier at level one is the rank-one frame map
  `StableAdams.RankOneFiberDegree.frameJ A X J (zeroRS 1)`;
* `frameBase_zero`: over the zero support the frame map is the base classifier after the
  projection to the unrigidified bar;
* `rf_rigidEval_weak`: if `RF.obj A` is sectioned over `X`, the evaluation `rigidEvalAug` of the
  rigid bar at every rigid support `S` is a weak equivalence.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.PrincipalizationUnitCorrection
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.RigidReedyU

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace StableAdams.PLocalStableAdamsConjecture

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section General

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (J : Vec 1)

/-- The grade summand of the strict May classifier at level one is the rank-one frame map at
zero support. -/
theorem zeroMayClassifierGrade_eq_frameJ :
    zeroMayClassifierGrade (RF.obj A) X J = frameJ A X J (zeroRS 1) := by
  unfold zeroMayClassifierGrade zeroMayClassifierEnr frameJ frameJpm
  rw [KArrowFunctor.singNerveMap_comp]
  rfl

/-- Over the zero support the frame map factors through the base classifier. -/
theorem frameBase_zero :
    frameBaseProj A X J (zeroRS 1) ≫ frameBaseJ A X J =
      frameJ A X J (zeroRS 1) ≫
        ((mayRigSK (selfEqFixedSmash X)).sec 1 J).map (RigidSubset.retr (zeroRS_le 1 (zeroRS 1))) :=
  frameJ_square A X J (zeroRS 1)

/-- The evaluation of the rigid bar at any support is a weak equivalence onto the singular
replacement of the section. -/
theorem rf_rigidEval_weak (hR : IsSectioned X (RF.obj A)) (S : RS 1) :
    SSetW.IsWeakEquivalence (rigidEvalAug (RF.obj A) X J S) :=
  rigidEvalAug_weak (RF.obj A) X J S
    (StableAdams.RigidSubsetReedyRealization.realizedRigidHyp (RF.obj A) X hR 1 J
      (StableAdams.RigidSubsetReedyRealization.RF_realized_reedy_serre A 1 J))

end General

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

local notation "X" => singularLocalTwoSphere p

end StableAdams.PLocalStableAdamsConjecture
