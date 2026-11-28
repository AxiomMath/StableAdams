module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.CoefficientRing
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PLocalFibrant
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.ChangeOfRings
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.UnitComparison
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZeroChangeOfRings
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonObj

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge
open StableAdams.EilenbergMacLaneRingSpectrum

attribute [local instance] stableModelStructure modModel

variable (R : Type) [CommRing R]

def normalized : Coef (coefficientSpectrum R) ≃+ R :=
  (coefficientTrueToOrderedIso R 0).addCommGroupIsoToAddEquiv.trans
    (coefficientPiZeroNormalized R)

theorem normalized_replacement (x : (piSeq 0).obj (coefficientSpectrum R)) :
    normalized R ((piSeq 0).map (omegaRepη.app (coefficientSpectrum R)) x) =
      coefficientPiZeroNormalized R x := by
  have := isIso_piSeq_omegaRepη (coefficient_isLevelKan R) (coefficient_isOmegaSpectrum R) 0
  change coefficientPiZeroNormalized R
    ((coefficientTrueToOrderedIso R 0).hom
      ((piSeq 0).map (omegaRepη.app (coefficientSpectrum R)) x)) = _
  congr 1
  exact ConcreteCategory.congr_hom
    (IsIso.hom_inv_id ((piSeq 0).map (omegaRepη.app (coefficientSpectrum R)))) x

theorem normalized_natural {S : Type} [CommRing S] (φ : R →+* S)
    (x : Coef (coefficientSpectrum R)) :
    normalized S ((trueGroups 0).map (coefficientSpectrumMap φ) x) =
      φ (normalized R x) := by
  have := isIso_piSeq_omegaRepη (coefficient_isLevelKan R) (coefficient_isOmegaSpectrum R) 0
  have hb := ConcreteCategory.bijective_of_isIso
    ((piSeq 0).map (omegaRepη.app (coefficientSpectrum R)))
  obtain ⟨y, rfl⟩ := hb.2 x
  have h := ConcreteCategory.congr_hom
    (trueGroups_naturality (coefficientSpectrumMap φ) 0) y
  change ((piSeq 0).map (omegaRepη.app (coefficientSpectrum S)))
      (((piSeq 0).map (coefficientSpectrumMap φ)) y) =
    ((trueGroups 0).map (coefficientSpectrumMap φ))
      (((piSeq 0).map (omegaRepη.app (coefficientSpectrum R))) y) at h
  exact (congrArg (normalized S) h.symm).trans
    ((normalized_replacement S _).trans
      ((coefficientPiZeroNormalized_natural φ y).trans
        (congrArg φ (normalized_replacement R y).symm)))

theorem normalized_quotient (p : ℕ) [Fact p.Prime]
    (x : Coef (coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p))) :
    normalized (ZMod p) ((trueGroups 0).map (coefficientQuotient p) x) =
      residueHom p (normalized (StableAdams.ArithmeticFractureSquare.PLocal.R p) x) :=
  normalized_natural (StableAdams.ArithmeticFractureSquare.PLocal.R p) (residueHom p) x

end StableAdams.EilenbergMacLanePiZero
