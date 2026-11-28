module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.VertexTuple
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.FaceTuples
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ D : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj D)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

theorem mayF4Tuple_faces_eq :
    @Eq (SObj CofSp 1)
      (mayOperatorBarTuple X ((mayOperatorBar X).δ 1 (mayF4BarEdge X J g)))
      (mayOperatorBarTuple X ((mayOperatorBar X).δ 0 (mayF4BarEdge X J g))) := by
  let C : SObj CofSp 1 := nativeZeroTupleOfGrade X J
  let a : SObj CofSp 1 := mayOperatorBarTuple X ((mayOperatorBar X).δ 1 (mayF4BarEdge X J g))
  let b : SObj CofSp 1 := mayOperatorBarTuple X ((mayOperatorBar X).δ 0 (mayF4BarEdge X J g))
  have ha : a = C := mayF4Tuple_initial X J g
  have hb : b = C := mayF4Tuple_terminal X J g
  exact @Eq.trans (SObj CofSp 1) a C b ha hb.symm

end StableAdams.EvenPicardSpectrum.MayRectification
