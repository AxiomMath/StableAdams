module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Restriction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def asCofSpectrumMap {X Y : PtSSet.{0}} (f : X ⟶ Y) :
    asCofSpectrum X ⟶ asCofSpectrum Y :=
  symmetricSuspension.map (PointedSSet.fromSimplicialPointed.map f)

theorem asCofSpectrumMap_WCW (p : ℕ) {X Y : PtSSet.{0}} (f : X ⟶ Y)
    (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    WCW (WJp p) (asCofSpectrumMap f) :=
  WOmega_le_WJp p _ (levelW_le_WOmega _ (freeMap_levelW_of_weak 0 _ hf))

theorem cofibrantCotensorRestriction_WCW (p : ℕ) {m n : SimplexCategory}
    (α : m ⟶ n) (A : PtSSet.{0}) [SSet.KanComplex (toSSet.obj A)] :
    WCW (WJp p) (asCofSpectrumMap (cotensorRestriction (SSet.stdSimplex.map α) A)) :=
  asCofSpectrumMap_WCW p _ (cotensorRestriction_weak _ A (simplexOperator_weak α))

end StableAdams.EvenPicardSpectrum.MayRectification
