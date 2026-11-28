module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.Basic
public import StableAdams.RingTheory.Localization.Int.AtPrime
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
public import StableAdams.AlgebraicTopology.Localization.Spectra.EilenbergMacLane
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.Fibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.OmegaReplacement
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.AlgebraicPermutativeCategories.RankLocal
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

variable (R : Type) [CommRing R]

def coefficientTrueToOrderedIso (q : ℤ) :
    (piSeq q).obj (omegaRep.obj (coefficientSpectrum R)) ≅
      (piSeq q).obj (coefficientSpectrum R) := by
  have := isIso_piSeq_omegaRepη (coefficient_isLevelKan R)
    (coefficient_isOmegaSpectrum R) q
  exact (asIso ((piSeq q).map (omegaRepη.app (coefficientSpectrum R)))).symm

theorem coefficientTruePi_isZero (q : ℤ) (hq : q ≠ 0) :
    IsZero ((piSeq q).obj (omegaRep.obj (coefficientSpectrum R))) :=
  IsZero.of_iso (coefficientPi_isZero R q hq) (coefficientTrueToOrderedIso R q)

theorem coefficient_jpFibrant (p : ℕ)
    (hR : ∀ s : ℕ, 0 < s → Nat.Coprime s p →
      Function.Bijective (fun x : R ↦ s • x)) :
    (Jp p).rlp (terminal.from (coefficientSpectrum R)) := by
  apply (rlp_genJp_terminal_iff_smul p _).2
  refine ⟨⟨coefficient_isLevelKan R, coefficient_isOmegaSpectrum R⟩, ?_⟩
  intro s q
  let e : (gammaSpace R).nabla.stableHomotopyGroup q ≃+
      (piSeq q).obj (coefficientSpectrum R) :=
    (AddEquiv.ofBijective (coefficientPiIso R q).hom.hom
      (ConcreteCategory.bijective_of_isIso (coefficientPiIso R q).hom)).symm
  exact smul_bijective_of_addEquiv e s.1 (smul_bijective_HM p hR s.1 s.2.1 s.2.2 q)

theorem localCoefficient_jpFibrant (p : ℕ) [Fact p.Prime] :
    (Jp p).rlp (terminal.from (coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p))) :=
  coefficient_jpFibrant _ p (smul_bijective_R p)

end StableAdams.EilenbergMacLaneRingSpectrum
