module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Basic
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.FaceTupleEq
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

abbrev nativeF4InitialGrothFiber :=
  (mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 1) (mayF4BarEdge X J g)).fiber

abbrev nativeF4TerminalGrothFiber :=
  (mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 0) (mayF4BarEdge X J g)).fiber

set_option maxHeartbeats 1000000 in
theorem nativeF4GrothFiber_target_eq :
    @Eq (SObj CofSp 1)
      (Arrow.mk (nativeF4InitialGrothFiber X J g)).right
      (Arrow.mk (nativeF4TerminalGrothFiber X J g)).right := by
  change @Eq (SObj CofSp 1)
    (mayOperatorBarTuple X ((mayOperatorBar X).δ 1 (mayF4BarEdge X J g)))
    (mayOperatorBarTuple X ((mayOperatorBar X).δ 0 (mayF4BarEdge X J g)))
  exact mayF4Tuple_faces_eq X J g

end StableAdams.EvenPicardSpectrum.MayRectification
