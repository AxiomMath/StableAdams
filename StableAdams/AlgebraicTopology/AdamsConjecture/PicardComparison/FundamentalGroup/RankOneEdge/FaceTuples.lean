module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.FaceRanks
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.VertexTuple
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private def tupleAtGrade (X : PtSSet.{1})
    [∀ D : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj D)] (R : Vec 1) :
    SObj CofSp 1 :=
  nativeZeroTupleOfGrade X R

variable (X : PtSSet.{1})
  [∀ D : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj D)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

set_option maxHeartbeats 1000000 in
theorem mayF4Tuple_initial :
    mayOperatorBarTuple X ((mayOperatorBar X).δ 1 (mayF4BarEdge X J g)) = tupleAtGrade X J :=
  (mayOperatorBarTuple_zeroOfGrade X ((mayOperatorBar X).δ 1 (mayF4BarEdge X J g))).trans
    (congrArg (nativeZeroTupleOfGrade X) (mayF4FaceGrade_initial X J g))

set_option maxHeartbeats 1000000 in
theorem mayF4Tuple_terminal :
    mayOperatorBarTuple X ((mayOperatorBar X).δ 0 (mayF4BarEdge X J g)) = tupleAtGrade X J :=
  (mayOperatorBarTuple_zeroOfGrade X ((mayOperatorBar X).δ 0 (mayF4BarEdge X J g))).trans
    (congrArg (nativeZeroTupleOfGrade X) (mayF4FaceGrade_terminal X J g))

end StableAdams.EvenPicardSpectrum.MayRectification
