module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.Fibrant
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.CoefficientMap
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.GammaSpaceComparisonNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.HZ.Classify
open StableAdams.SegalSphereSpectrum.SphereCells StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

variable (R : Type) [CommRing R]

theorem segal_generator_cast :
    spectrumGenerator R segalSphere ≫ (segalLinearIso R).hom =
      sphereToHZ ≫ coefMap (Int.castRingHom R).toAddMonoidHom := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext m
  apply Pointed.Hom.ext
  funext x
  rcases x with ⟨x⟩
  change finiteToVec R ((sphere n).obj m)
      (e (X := FinPt.toPointed.obj ((sphere n).obj m)) (ULift.up x)) =
    vecMap (Int.castRingHom R).toAddMonoidHom ((sphere n).obj m) (hurewVec x)
  erw [finiteToVec_e]
  apply Subtype.ext
  funext y
  change (if y = x ∧ x ≠ 0 then (1 : R) else 0) =
    Int.castRingHom R (if y = x ∧ x ≠ 0 then 1 else 0)
  split_ifs <;> simp

theorem coefficient_unit_HR :
    forgetSeq.map (MonObj.one (X := coefficientSpectrum R)) ≫ (coefficientHRIso R).hom =
      segalSymIso.inv ≫ sphereToHZ ≫ coefMap (Int.castRingHom R).toAddMonoidHom := by
  rw [coefficient_unit_linear, Category.assoc, nativeLinear_coefficientHRIso,
    ← Category.assoc, ← spectrumGenerator_natural, Category.assoc, segal_generator_cast]

def coefficientPiZeroNormalized : (piSeq 0).obj (coefficientSpectrum R) ≃+ R :=
  (coefficientPiIso R 0).addCommGroupIsoToAddEquiv.trans (vertexAddEquiv R).symm

theorem coefficientPiZeroNormalized_unit (x : (piSeq 0).obj (𝟙_ SymmetricSpectrum)) :
    coefficientPiZeroNormalized R
      (((piSeq 0).map (MonObj.one (X := coefficientSpectrum R))).hom x) =
        (symSpherePiZeroEquiv x : R) := by
  let z := (Spectrum.stableHomotopyGroupMap segalSymIso.inv 0).hom x
  have h := congrArg (fun f ↦ (Spectrum.stableHomotopyGroupMap f 0).hom x) (coefficient_unit_HR R)
  simp only [Spectrum.stableHomotopyGroupMap_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
  change (vertexAddEquiv R).symm
      ((Spectrum.stableHomotopyGroupMap (coefficientHRIso R).hom 0).hom
        ((Spectrum.stableHomotopyGroupMap (forgetSeq.map (MonObj.one (X := coefficientSpectrum R))) 0).hom x)) =
    (symSpherePiZeroEquiv x : R)
  erw [h]
  have hc := coefMap_vertex (Int.castRingHom R).toAddMonoidHom
    ((vertexAddEquiv ℤ).symm ((Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom z))
  rw [AddEquiv.apply_symm_apply] at hc
  change (vertexAddEquiv R).symm
      ((Spectrum.stableHomotopyGroupMap (coefMap (Int.castRingHom R).toAddMonoidHom) 0).hom
        ((Spectrum.stableHomotopyGroupMap sphereToHZ 0).hom z)) = _
  erw [hc, AddEquiv.symm_apply_apply]
  rfl

end StableAdams.EilenbergMacLaneRingSpectrum
