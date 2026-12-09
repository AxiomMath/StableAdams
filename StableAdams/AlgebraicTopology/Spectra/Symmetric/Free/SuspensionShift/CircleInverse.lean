module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.LevelPushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.StableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `F_1S⁰` inverts `F_0C`, and ordinary stable equivalences are `p`-local

* `invCirc : F_1S⁰ ∧ F_0C ⟶ 𝕊`, the actual composite
  `F_1S⁰ ∧ F_0C ≅ F_1(S⁰ ∧ C) ≅ F_1C --λ_0--> F_0S⁰ ≅ 𝕊` (`freeFreeIso`, the left unitor, `λ_0`,
  `freeZeroUnitIso`); **`invCirc_WOmega`**: it is a stable equivalence.  Both factors are cofibrant, so
  this smash is the derived one: `F_1S⁰` is a stable inverse of `F_0C` (the record's
  "`F_0C` has inverse `F_1S⁰`").  `invCirc_WJp`: also `p`-locally.
* **`WOmega_le_WJp`**: every stable equivalence is a `p`-local stable equivalence.
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- **Ordinary stable equivalences are `p`-local stable equivalences.** -/
theorem WOmega_le_WJp (p : ℕ) : WOmega ≤ WJp p := fun _ _ _ hf Z hZ hZp =>
  hf Z hZ ((rlp_genJ_terminal_iff_omega Z).1 (rlp_J_of_rlp_Jp p hZp)).1
    ((rlp_genJ_terminal_iff_omega Z).1 (rlp_J_of_rlp_Jp p hZp)).2

/-- `F_1S⁰ ∧ F_0C ⟶ 𝕊`. -/
noncomputable def invCirc :
    (freeSpectrum 1).obj (𝟙_ PointedSSet.{0}) ⊗ (freeSpectrum 0).obj PointedSSet.circle ⟶
      𝟙_ SymmetricSpectrum :=
  (freeFreeIso 1 0 (𝟙_ PointedSSet.{0}) PointedSSet.circle).hom ≫
    (freeSpectrum 1).map (λ_ PointedSSet.circle).hom ≫ lam 0 ≫ freeZeroUnitIso.hom

/-- **`F_1S⁰` is a stable inverse of `F_0C`.** -/
theorem invCirc_WOmega : WOmega invCirc :=
  WOmega.comp_mem _ _ (WOmega.of_iso _)
    (WOmega.comp_mem _ _ (WOmega.of_iso ((freeSpectrum 1).mapIso (λ_ PointedSSet.circle)))
      (WOmega.comp_mem _ _ (lam_WOmega 0) (WOmega.of_iso _)))

theorem invCirc_WJp (p : ℕ) : WJp p invCirc := WOmega_le_WJp p _ invCirc_WOmega

end StableAdams.ConnectiveComplexKTheory.SymStab
