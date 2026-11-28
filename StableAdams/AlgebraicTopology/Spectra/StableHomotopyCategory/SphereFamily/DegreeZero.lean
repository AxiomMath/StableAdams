module

public import StableAdams.AlgebraicTopology.Spectra.StableHomotopyCategory.SphereFamily.StageSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree zero: `sphRep 0` and `sphereHomEquivTrue0`

`sph 0 = F₂S²` is `sphereA`, and **`sphere0_eq`**: the identification
`sphereHomEquivTrue0 E ψ` (through which `unitClass`, `Coef` and the actual unit are defined) is `sphRep 0` applied
after the stable equivalence `sphereW : F₂S² ⟶ 𝟙`.
-/

open CategoryTheory MonoidalCategory StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct

theorem sph_zero : sph 0 = sphereA := rfl

/-- **The degree-zero identification is `sphRep 0` after `sphereW`.** -/
theorem sphere0_eq (E : SymmetricSpectrum) (ψ : LS.obj (𝟙_ SymmetricSpectrum) ⟶ LS.obj E) :
    sphereHomEquivTrue0 E ψ = sphRep 0 E (LS.map sphereW ≫ ψ) := by
  simp only [sphereHomEquivTrue0, sphRep, Equiv.trans_apply, Iso.homCongr_apply, Iso.trans_symm, Iso.trans_inv,
    asIso_hom, Category.assoc, Iso.symm_inv, Functor.mapIso_hom]
  rfl

end StableAdams.AlgebraicPermutativeCategories.CoefProduct
