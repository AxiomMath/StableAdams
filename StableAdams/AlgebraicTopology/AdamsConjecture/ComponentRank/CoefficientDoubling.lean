module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Basic
import StableAdams.AlgebraicTopology.Picard.Even.HomotopyPullback
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
open StableAdams.EvenPicardSpectrum StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.ConnectiveComplexKTheory.HZ.Postnikov
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
open Simplicial Opposite

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace StableAdams.PLocalStableAdamsConjecture
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory


private abbrev rankFactor := fibRep Positive.stF (spQMap doubleSpectrum)

private abbrev rankFactorI : rankSpectrumTarget ⟶ (rankFactor : Spectrum.{1}) :=
  fibRepI Positive.stF (spQMap doubleSpectrum)

private abbrev rankFactorP : (rankFactor : Spectrum.{1}) ⟶ rankSpectrumTarget :=
  fibRepP Positive.stF (spQMap doubleSpectrum)

private abbrev integerDoubleGamma : liftedIntegerGamma ⟶ liftedIntegerGamma :=
  StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift.gammaULMap (gammaMonoidMap ((2 : ℕ) • AddMonoidHom.id ℤ))

/-- Multiplication by two on the shared integral coefficient spectrum of Theorem 5.12. -/
abbrev placIntegralDegreeDouble : liftedIntegerGamma.nabla ⟶ liftedIntegerGamma.nabla :=
  GammaSpace.nablaMap integerDoubleGamma

private abbrev integerToNativeGamma : liftedIntegerGamma ⟶ rankGammaTarget := coefficientIso.inv

end StableAdams.PLocalStableAdamsConjecture
