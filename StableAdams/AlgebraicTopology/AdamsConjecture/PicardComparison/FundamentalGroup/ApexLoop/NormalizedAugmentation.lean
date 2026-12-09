module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RectifiedEdge
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌
private abbrev one := FinPt.of 1

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

theorem mayF4NormalizedAugmentation_edge :
    GammaHom.ap (augmentationOfSpan (inversePairLabelMay X) (mayOperatorBarFirstProjection X)
      (mayOperatorBarFirstOver X ≫ operatorBarToTotal (inversePairLabelMay X))) 1 d₁
        (mayF4RectifiedEdge X J g) = mayUnaryConstantSimplex X (mayF4UnaryArrow X J g) := by
  let A := inversePairLabelMay X
  let a := mayOperatorBarFirstOver X ≫ operatorBarToTotal A
  let raw := PicardOverBase.rawFunctor.map a ≫ counitOnFinitePointed A
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (quotient_normalizeTo raw one) d₁)
    (mayF4SubdivisionPair X J g)
  change GammaHom.ap (augmentationOfSpan A (mayOperatorBarFirstProjection X) a) 1 d₁
      (mayF4RectifiedEdge X J g) = _ at h
  exact h.trans (mayF4_rawAugmentation X J g)

end StableAdams.EvenPicardSpectrum.MayRectification
