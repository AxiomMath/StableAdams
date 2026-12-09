module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Label
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

theorem mayF4FaceGrade_initial :
    mayOperatorBarGrade X ((mayOperatorBar X).δ 1 (mayF4BarEdge X J g)) = J :=
  (mayOperatorBarGrade_restrict X (SimplexCategory.δ (n := 0) 1) (mayF4BarEdge X J g)).trans
    (show mayOperatorBarGrade X (mayF4BarEdge X J g) = J from mayF4BarGrade X J g)

theorem mayF4FaceGrade_terminal :
    mayOperatorBarGrade X ((mayOperatorBar X).δ 0 (mayF4BarEdge X J g)) = J :=
  (mayOperatorBarGrade_restrict X (SimplexCategory.δ (n := 0) 0) (mayF4BarEdge X J g)).trans
    (mayF4BarGrade X J g)

end StableAdams.EvenPicardSpectrum.MayRectification
