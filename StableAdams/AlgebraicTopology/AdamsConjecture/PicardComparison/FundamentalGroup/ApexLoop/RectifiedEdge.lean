module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TerminalSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.Augmentation
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CounitFiberEdge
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

private theorem mayF4Subdivision_base :
    ((mayOperatorBarFirstProjection X).app d₁ (mayF4SubdivisionEdge X J g)).obj (Fin.last 1) = CoCart.pt 1 := by
  change ((nerveMap (firstTag (mayOperatorBarTag X))).app d₁
    (mayF4SubdivisionEdge X J g)).obj (Fin.last 1) = _
  rw [nerveMap_firstTag]
  change ((mayOperatorBarTag X).app d₁
    ((firstVertexMap (mayOperatorBar X)).app d₁ (mayF4SubdivisionEdge X J g))).obj (Fin.last 1) = _
  rw [mayF4Subdivision_first]
  rfl

def mayF4SubdivisionPair : (PicardGamma.diagram (mayOperatorBarFirstProjection X)).obj one _⦋1⦌ :=
  CommaRect.ofPair (mayOperatorBarFirstProjection X) (mayF4SubdivisionEdge X J g)
    (eqToHom (mayF4Subdivision_base X J g))

def mayF4RectifiedEdge : ((PicardGamma.gamma (mayOperatorBarFirstProjection X)).obj.obj one).obj d₁ :=
  ((GammaNormalize.quotientMap (PicardGamma.diagram (mayOperatorBarFirstProjection X))).app one).app
    d₁ (mayF4SubdivisionPair X J g)

theorem mayF4_rawAugmentation :
    let A := inversePairLabelMay X
    let a := mayOperatorBarFirstOver X ≫ operatorBarToTotal A
    ((PicardOverBase.rawFunctor.map a ≫ counitOnFinitePointed A).app one).app
      d₁ (mayF4SubdivisionPair X J g) = mayUnaryConstantSimplex X (mayF4UnaryArrow X J g) := by
  intro A a
  let Y := rectifiedTotalDiagram A
  let b := CoCart.pt 1
  let x := mayUnaryConstantSimplex X (mayF4UnaryArrow X J g)
  let c := mayF4SubdivisionEdge X J g
  let h := mayF4Subdivision_base X J g
  change (CommaRect.counitApp Y b).app d₁
    ((CommaRect.LBf a.left (Over.w a) b).app d₁
      (CommaRect.ofPair (mayOperatorBarFirstProjection X) c (eqToHom h))) = x
  have hβ : a.left.app d₁ c = (RelNerve.fiberIncl Y b).app d₁ x :=
    mayF4Subdivision_beta X J g
  exact counit_LBf_fiber a.left (Over.w a) b c x h hβ

end StableAdams.EvenPicardSpectrum.MayRectification
