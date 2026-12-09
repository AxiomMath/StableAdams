module

public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.SingularCocone
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.CGWH
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.CGWHSingularComplex
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Simplicial Opposite Topology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SingularSmash StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SmashingLocalization StableAdams.ConnectiveComplexKTheory.ModStab

namespace StableAdams.LocalizationTelescopeStages.UnitTransport

theorem nativeSigma_eta_isIso (p : ℕ) (S : Submonoid ℤ) (A : PtCGWH.{0})
    (h : WJp p ((freeSpectrum 0).map (singular.map (etaHom S (forget.obj A))))) :
    IsIso ((sigmaP p).map (etaCGWH S A)) :=
  nativeSigma_isIso p (etaCGWH S A) h

end StableAdams.LocalizationTelescopeStages.UnitTransport
