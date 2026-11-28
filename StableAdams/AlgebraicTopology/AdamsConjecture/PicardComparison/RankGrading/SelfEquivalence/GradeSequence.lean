module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})

/-- The diagram of literal May grades with its tensor-by-one successor maps. -/
def mayZeroSectionGammaGradeSeq : ℕ ⥤ SSet.{1} :=
  Functor.ofSequence (mayZeroSectionGammaGradeTensorMap X)

end StableAdams.EvenPicardSpectrum
