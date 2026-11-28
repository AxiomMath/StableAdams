module

public import StableAdams.AlgebraicTopology.Picard.UnitComponent.StableLoopCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup StableAdams.PicardGammaSpace StableAdams.MappingTorusLoopClass

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

abbrev mayZeroSectionSpectrum : Spectrum.{1} :=
  ((StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (StableAdams.SectionedFibrationClassification.CBar.singularLocalTwoSphere p)).nabla : Spectrum.{1})

abbrev mayApex : Spectrum.{1} :=
  ((StableAdams.EvenPicardSpectrum.MayRectification.sphereMayOperatorBarGamma p).nabla : Spectrum.{1})

/-- The checked May roof `mayZeroSectionGamma.nabla ← rectified.nabla → evenPicard`, both legs for `p` prime. -/
abbrev mayToEvenPicardHo : Ho.obj (mayZeroSectionSpectrum p) ⟶ Ho.obj (evenPicardSpectrum p) :=
  roofMap (StableAdams.EvenPicardSpectrum.MayRectification.sphereMayOperatorBarToZeroSection p)
    (StableAdams.EvenPicardSpectrum.MayRectification.rectifiedMayToEvenPicard p)
    (StableAdams.EvenPicardSpectrum.MayRectification.sphereMayOperatorBarToZeroSection_weak p)

variable {p q hpq}

end StableAdams.PLocalStableAdamsConjecture
