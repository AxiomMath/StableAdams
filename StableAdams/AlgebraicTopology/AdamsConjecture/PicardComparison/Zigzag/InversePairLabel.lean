module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Grading
import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Special
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (P : PermCat.{u})

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

abbrev inversePairLabelMay (X : SmashPow.PtSSet.{1}) : GammaSpace.{1} :=
  (mayGradedE (selfEqDiscreteFixedSmash X)).E

def forgetLabelPairs (X : SmashPow.PtSSet.{1}) : inversePairLabelMay X ⟶ (BGX X).G.E :=
  (gradedW (selfEqDiscreteFixedSmash X)).f

theorem forgetLabelPairs_levelWeak (X : SmashPow.PtSSet.{1}) :
    GammaSpace.IsLevelWeakEquivalence (forgetLabelPairs X).hom :=
  singW_level_weak (selfEqDiscreteFixedSmash X)

end StableAdams.EvenPicardSpectrum.MayRectification
