/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalized `π₀` of the `p`-local unit symmetric spectrum

For a prime `p`, `R = StableAdams.SmashingLocalization.Rp p = Lc p 𝟙` is the retained central `p`-local
reflection of the symmetric sphere spectrum, with unit `centralUnit p 𝟙 : 𝟙 ⟶ R`.

* **`localSpherePiZeroEquiv p : π₀ R ≃+ ℤ_{(p)}`** (`π₀ = (piSeq 0).obj`, `ℤ_{(p)} = StableAdams.ArithmeticFractureSquare.PLocal.R p`);
* **`localSpherePiZeroEquiv_unit`**: for every `x : π₀ 𝟙`,
  `localSpherePiZeroEquiv p (π₀(centralUnit p 𝟙) x) = algebraMap ℤ ℤ_{(p)} (symSpherePiZeroEquiv x)`,
  where `symSpherePiZeroEquiv : π₀ 𝟙 ≃+ ℤ` is the Segal/native sphere identification.

The equivalence is the unique comparison of localizations (`IsLocalizedModule.linearEquiv`) between
`π₀(u) ∘ e⁻¹ : ℤ ⟶ π₀ R` (`StableAdams.PLocalPicardGroup.LocalSphere.isLocalizedModule_piZero`) and `ℤ ⟶ ℤ_{(p)}`
(`StableAdams.PLocalPicardGroup.LocalSphere.isLocalizedModule_R`).
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace StableAdams.EtaleHomotopyType.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

variable (p : ℕ) [Fact p.Prime]

/-- **The normalized `π₀` of the `p`-local unit symmetric spectrum**: `π₀ (L_p 𝕊) ≃+ ℤ_{(p)}`. -/
def localSpherePiZeroEquiv :
    ((StableAdams.SectionedFibrationClassification.SymStab.piSeq 0).obj (StableAdams.SmashingLocalization.Rp p)) ≃+ StableAdams.ArithmeticFractureSquare.PLocal.R p :=
  letI := StableAdams.PLocalPicardGroup.LocalSphere.isLocalizedModule_piZero p
  letI := StableAdams.PLocalPicardGroup.LocalSphere.isLocalizedModule_R p
  (IsLocalizedModule.linearEquiv (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl
    (StableAdams.PLocalPicardGroup.LocalSphere.fR p).toIntLinearMap (StableAdams.PLocalPicardGroup.LocalSphere.algHom p).toIntLinearMap).toAddEquiv

/-- **Normalization**: on the image of `π₀ 𝕊` under the central unit, `localSpherePiZeroEquiv` is the
integer normalization `symSpherePiZeroEquiv` followed by `ℤ ⟶ ℤ_{(p)}`. -/
theorem localSpherePiZeroEquiv_unit
    (x : (StableAdams.SectionedFibrationClassification.SymStab.piSeq 0).obj (𝟙_ SymmetricSpectrum)) :
    localSpherePiZeroEquiv p (((StableAdams.SectionedFibrationClassification.SymStab.piSeq 0).map
        (StableAdams.SmashingLocalization.centralUnit p (𝟙_ SymmetricSpectrum))).hom x) =
      algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.SegalSphereSpectrum.SphereCells.symSpherePiZeroEquiv x) := by
  have hx : ((StableAdams.SectionedFibrationClassification.SymStab.piSeq 0).map
      (StableAdams.SmashingLocalization.centralUnit p (𝟙_ SymmetricSpectrum))).hom x =
      (StableAdams.PLocalPicardGroup.LocalSphere.fR p).toIntLinearMap (StableAdams.SegalSphereSpectrum.SphereCells.symSpherePiZeroEquiv x) := by
    change _ = ((StableAdams.SectionedFibrationClassification.SymStab.piSeq 0).map _).hom
      ((StableAdams.SegalSphereSpectrum.SphereCells.symSpherePiZeroEquiv).symm
        (StableAdams.SegalSphereSpectrum.SphereCells.symSpherePiZeroEquiv x))
    rw [AddEquiv.symm_apply_apply]
  rw [hx]
  have := StableAdams.PLocalPicardGroup.LocalSphere.isLocalizedModule_piZero p
  have := StableAdams.PLocalPicardGroup.LocalSphere.isLocalizedModule_R p
  exact IsLocalizedModule.linearEquiv_apply (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl
    (StableAdams.PLocalPicardGroup.LocalSphere.fR p).toIntLinearMap (StableAdams.PLocalPicardGroup.LocalSphere.algHom p).toIntLinearMap _
