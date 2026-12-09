module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.UnitComparison
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.ChangeOfRings
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.GammaSpaceComparisonNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

theorem coefficientPiZeroNormalized_natural (x : (piSeq 0).obj (coefficientSpectrum R)) :
    coefficientPiZeroNormalized S (((piSeq 0).map (coefficientSpectrumMap φ)).hom x) =
      φ (coefficientPiZeroNormalized R x) := by
  apply (vertexAddEquiv S).injective
  change vertexAddEquiv S ((vertexAddEquiv S).symm
    ((Spectrum.stableHomotopyGroupMap (coefficientHRIso S).hom 0).hom
      ((Spectrum.stableHomotopyGroupMap (forgetSeq.map (coefficientSpectrumMap φ)) 0).hom x))) = _
  rw [AddEquiv.apply_symm_apply]
  have h := congrArg (fun f ↦ (Spectrum.stableHomotopyGroupMap f 0).hom x)
    (coefficientHRIso_natural φ)
  simp only [Spectrum.stableHomotopyGroupMap_comp, AddCommGrpCat.hom_comp] at h
  erw [h]
  have hx : (Spectrum.stableHomotopyGroupMap (coefficientHRIso R).hom 0).hom x =
      vertexAddEquiv R (coefficientPiZeroNormalized R x) :=
    ((vertexAddEquiv R).apply_symm_apply _).symm
  change (Spectrum.stableHomotopyGroupMap (GammaSpace.nablaMap (gammaMonoidMap φ.toAddMonoidHom)) 0).hom
    ((Spectrum.stableHomotopyGroupMap (coefficientHRIso R).hom 0).hom x) = _
  erw [hx]
  exact vertexClass_natural φ.toAddMonoidHom _

variable (p : ℕ) [Fact p.Prime]

end StableAdams.EilenbergMacLaneRingSpectrum
