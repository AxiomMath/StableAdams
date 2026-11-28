module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.CotensorEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

abbrev nativeQLoc (p : ℕ) := (WCW (WJp p)).Q

theorem nativeCofibrantCotensorIso (p : ℕ) (Y : PtSSet.{0}) (k q : ℕ)
    (v : ⦋0⦌ ⟶ ⦋q⦌) :
    IsIso ((nativeQLoc p).map (asCofSpectrumMap (cotensorAtVertex v (maySingularPower Y k)))) :=
  CategoryTheory.Localization.inverts (nativeQLoc p) (WCW (WJp p)) _
    (asCofSpectrumMap_WCW p _ (nativeCotensorAtVertex_weak Y k v))

theorem nativeCofibrantCotensorAtVertex_Q_eq (p : ℕ) (Y : PtSSet.{0}) (k : ℕ)
    (v w : ⦋0⦌ ⟶ ⦋1⦌) :
    (nativeQLoc p).map (asCofSpectrumMap (cotensorAtVertex v (maySingularPower Y k))) =
      (nativeQLoc p).map (asCofSpectrumMap (cotensorAtVertex w (maySingularPower Y k))) := by
  letI := nativeCofibrantCotensorIso p Y k 1 v
  exact cofibrantCotensorAtVertex_map_eq (nativeQLoc p) (maySingularPower Y k) v w

end StableAdams.EvenPicardSpectrum.MayRectification
