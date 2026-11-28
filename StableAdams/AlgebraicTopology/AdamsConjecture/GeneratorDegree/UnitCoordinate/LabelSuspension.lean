module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.SelfMapSuspension
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (a : SM (singularLocalTwoSphere p) 1)

abbrev literalFrameOfUnaryLabel :=
  literalUnaryFrameAtVertex p (ContinuousMap.const (simplexParameter 0) a) (𝟙 ⦋0⦌)

theorem nativeRankOneSuspendedLabel_literal :
    nativeRankOneSuspendedLabel (singularLocalTwoSphere p) a =
      asCofSpectrumMap (nativeUnaryFrameSimpMap p 0 (literalFrameOfUnaryLabel p a)
        (literalUnaryFrameAtVertex_base p _ _)) := rfl

theorem nativeRankOneSuspendedLabel_specifiedSquare :
    (obPF p).map (nativeRankOneSuspendedLabel (singularLocalTwoSphere p) a) ≫
      (specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom =
    (derivedModelIso p (nativeUnarySpecifiedModel p 0)).hom ≫
      (sigmaP p).map (nativeUnaryFrameDescent p 0 (literalFrameOfUnaryLabel p a)
        (literalUnaryFrameAtVertex_base p _ _)) ≫
      (originalEtaIso p).inv ≫ (theta2 p).hom := by
  rw [nativeRankOneSuspendedLabel_literal p a]
  exact nativeUnaryFrameSpecifiedSquare p 0 _ (literalUnaryFrameAtVertex_base p _ _)

end StableAdams.EvenPicardSpectrum.MayRectification
