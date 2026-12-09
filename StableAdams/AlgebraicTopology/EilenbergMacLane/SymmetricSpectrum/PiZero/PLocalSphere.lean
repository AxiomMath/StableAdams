module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.RingEquiv
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PLocalUnit
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.PiZeroEquiv
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.PLocalUnitCoordinate
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge
open StableAdams.EilenbergMacLaneRingSpectrum StableAdams.SmashingLocalization StableAdams.EtaleHomotopyType.LocalSphere
variable (p : ℕ) [Fact p.Prime]

theorem localSphere_omega_unit_isIso (q : ℤ) :
 IsIso ((piSeq q).map (omegaRepη.app (Rp p))) :=
 isIso_piSeq_omegaRepη
  ((rlp_genJp_terminal_iff_smul p (Rp p)).1 (Rp_local p)).1.1
  ((rlp_genJp_terminal_iff_smul p (Rp p)).1 (Rp_local p)).1.2 q

def localSphereTrueToOrderedIso (q : ℤ) :
 (trueGroups q).obj (Rp p) ≅ (piSeq q).obj (Rp p) := by
 have := localSphere_omega_unit_isIso p q
 exact (asIso ((piSeq q).map (omegaRepη.app (Rp p)))).symm

def localSphereTruePiZeroEquiv :
 (trueGroups 0).obj (Rp p) ≃+ StableAdams.ArithmeticFractureSquare.PLocal.R p :=
 (localSphereTrueToOrderedIso p 0).addCommGroupIsoToAddEquiv.trans
  (localSpherePiZeroEquiv p)

theorem localSphereTruePiZeroEquiv_replacement (x : (piSeq 0).obj (Rp p)) :
 localSphereTruePiZeroEquiv p ((piSeq 0).map (omegaRepη.app (Rp p)) x) =
 localSpherePiZeroEquiv p x := by
 have := localSphere_omega_unit_isIso p 0
 change localSpherePiZeroEquiv p
  ((localSphereTrueToOrderedIso p 0).hom
   ((piSeq 0).map (omegaRepη.app (Rp p)) x)) = _
 congr 1
 exact ConcreteCategory.congr_hom
  (IsIso.hom_inv_id ((piSeq 0).map (omegaRepη.app (Rp p)))) x

theorem localizedCoefficientUnit_truePiZero (x : (trueGroups 0).obj (Rp p)) :
 coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)
  ((trueGroups 0).map (localizedCoefficientUnit p) x) =
 localSphereTruePiZeroEquiv p x := by
 have := localSphere_omega_unit_isIso p 0
 obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
  ((piSeq 0).map (omegaRepη.app (Rp p)))).2 x
 have h := ConcreteCategory.congr_hom
  (trueGroups_naturality (localizedCoefficientUnit p) 0) y
 change ((piSeq 0).map (omegaRepη.app (coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p))))
  (((piSeq 0).map (localizedCoefficientUnit p)) y) =
  ((trueGroups 0).map (localizedCoefficientUnit p))
   (((piSeq 0).map (omegaRepη.app (Rp p))) y) at h
 exact (congrArg (coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)) h.symm).trans
  ((normalized_replacement _ _).trans
   ((localizedCoefficientUnit_piZero p y).trans
    (localSphereTruePiZeroEquiv_replacement p y).symm))

end StableAdams.EilenbergMacLanePiZero
