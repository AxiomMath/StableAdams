module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory

universe u

namespace StableAdams.SegalSpectrumWeakEquivalence

theorem nablaLevelwise {B B' : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{u}} (φ : B ⟶ B')
    (hφ : ∀ S : StableAdams.GammaSpaceHomotopyTheory.FinPt,
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (φ.hom.app S))) :
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsLevelWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.GammaSpace.nablaMap φ) :=
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence φ hφ

theorem nablaStable {B B' : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{u}} (φ : B ⟶ B')
    (hφ : ∀ S : StableAdams.GammaSpaceHomotopyTheory.FinPt,
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (φ.hom.app S))) :
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.GammaSpace.nablaMap φ) :=
  StableAdams.GammaSpaceHomotopyTheory.Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence (nablaLevelwise φ hφ)

theorem matrixRequestedType {B B' : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{0}} (φ : B ⟶ B')
    (hφ : ∀ S : StableAdams.GammaSpaceHomotopyTheory.FinPt,
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (φ.hom.app S))) :
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.GammaSpace.nablaMap φ) :=
  nablaStable φ hφ

end StableAdams.SegalSpectrumWeakEquivalence
