module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.Iterate
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free levels are integer sphere shifts

* `sphShift n : F_nS⁰ ∧ F₀(Sⁿ) ⟶ 𝕊` (with `Sⁿ = sphK n S⁰ = S¹ ∧ ⋯ ∧ S¹ ∧ S⁰`), the actual composite
  `F_nS⁰ ∧ F₀Sⁿ ≅ F_{n+0}(S⁰ ∧ Sⁿ) ≅ F_{0+n}Sⁿ --lamKIter 0 n--> F₀S⁰ ≅ 𝕊`;
* **`sphShift_WOmega`**: it is a stable equivalence. Both
  factors are cofibrant, so `F_nS⁰` is a stable inverse of `Σⁿ𝕊 = F₀Sⁿ`: `F_nS⁰ ≃ Σ⁻ⁿ𝕊`.
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- Index cast of a free spectrum. -/
def freeCast {a b : ℕ} (h : a = b) (K : PointedSSet.{0}) :
    (freeSpectrum a).obj K ≅ (freeSpectrum b).obj K := eqToIso (by rw [h])

/-- `F_nS⁰ ∧ F₀Sⁿ ⟶ 𝕊`. -/
def sphShift (n : ℕ) :
    (freeSpectrum n).obj (𝟙_ PointedSSet.{0}) ⊗ (freeSpectrum 0).obj (sphK n (𝟙_ PointedSSet.{0})) ⟶
      𝟙_ SymmetricSpectrum :=
  (freeFreeIso n 0 (𝟙_ PointedSSet.{0}) (sphK n (𝟙_ PointedSSet.{0}))).hom ≫
    (freeSpectrum (n + 0)).map (λ_ (sphK n (𝟙_ PointedSSet.{0}))).hom ≫
    (freeCast (by omega : n + 0 = 0 + n) _).hom ≫ lamKIter 0 n (𝟙_ PointedSSet.{0}) ≫
    freeZeroUnitIso.hom

/-- **`F_nS⁰` is a stable inverse of `F₀Sⁿ`** (`F_nS⁰ ≃ Σ⁻ⁿ𝕊`). -/
theorem sphShift_WOmega (n : ℕ) : WOmega (sphShift n) :=
  WOmega.comp_mem _ _ (WOmega.of_iso _)
    (WOmega.comp_mem _ _ (WOmega.of_iso ((freeSpectrum (n + 0)).mapIso (λ_ _)))
      (WOmega.comp_mem _ _ (WOmega.of_iso _)
        (WOmega.comp_mem _ _ (lamKIter_WOmega 0 n _) (WOmega.of_iso _))))

end

end StableAdams.ConnectiveComplexKTheory.SymStab
