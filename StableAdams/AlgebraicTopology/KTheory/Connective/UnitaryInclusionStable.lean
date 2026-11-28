module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PreservesWeakEquivalences
import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryInclusionLevelwise
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable comparison `kuGeom ≃ BGL^top(ℂ).nabla`

Inputs: the levelwise weak equivalence `isLevelWeakEquivalence_inclΓ` of the unitary inclusion
`inclΓ : KGeom ⟶ BGLnat` (both Γ-spaces built independently, `KGeom` from the unitary permutative category), and the
generic preservation `StableAdams.SegalSpectrumWeakEquivalence.matrixRequestedType` (objectwise weak equivalences of
Γ-spaces give stable weak equivalences of `∇`).

* **`inclSpec_isStableWeakEquivalence`**: `inclSpec = ∇(inclΓ)` is a stable weak equivalence
  `kuGeom ⟶ BGLnat.nabla`;
* `hoQ`, `isIso_hoQ_inclSpec`: it becomes an isomorphism in `Ho(Spe)` (the localization at the stable weak
  equivalences).

Connectivity of `kuGeom` and the
derived-zero/telescope comparison are not established here.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **`∇(inclΓ) : kuGeom ⟶ BGL^top(ℂ).nabla` is a stable weak equivalence.** -/
theorem inclSpec_isStableWeakEquivalence : Spectrum.IsStableWeakEquivalence inclSpec :=
  StableAdams.SegalSpectrumWeakEquivalence.matrixRequestedType inclΓ isLevelWeakEquivalence_inclΓ

/-- The localization functor `Spe ⥤ Ho(Spe)` at the stable weak equivalences. -/
abbrev hoQ : Spectrum.{0} ⥤ SegalSpectrification.HoSpectra.{0} := (RelativeCategoryHammocks.stableWeakEquivalences.{0}).Q

instance isIso_hoQ_inclSpec : IsIso (hoQ.map inclSpec) :=
  Localization.inverts hoQ RelativeCategoryHammocks.stableWeakEquivalences inclSpec inclSpec_isStableWeakEquivalence

end StableAdams.ConnectiveComplexKTheory.KGeom
