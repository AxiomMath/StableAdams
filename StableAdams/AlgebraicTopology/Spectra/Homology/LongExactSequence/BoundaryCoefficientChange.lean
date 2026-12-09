module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ChangeOfCoefficients
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomologyBoundary
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomologyUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Change of coefficients commutes with the homology boundary

For a map `φ : K ⟶ K'` of symmetric spectra, with its replacement `qφ = Q φ : QK ⟶ QK'`:

* `toH_cmap`, **`hat_cmap`**: the `H`-classes of `φ_* x` are `[qφ] ▷ [QE]` of those of `x`;
* `bdryM_whiskerRight`: `bdryM` is natural in the coefficient factor;
* **`cmap_hbdry`**: `φ_* (∂_δ x) = ∂_δ (φ_* x)` for every boundary `δ : [QE'] ⟶ L ⊗ [QE]`;
* `coef_cls`: `π₀ φ` sends the strict class of `g : 𝟙 ⟶ K` to the strict class of `g ≫ φ`.
-/

open CategoryTheory Limits MonoidalCategory MonObj HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

variable {K K' : SymmetricSpectrum} [MonObj K] [MonObj K'] (φ : K ⟶ K')

/-- The replacement `Q φ : QK ⟶ QK'` as a map of cofibrant spectra. -/
abbrev qφ : Kq K ⟶ Kq K' := qmap φ

theorem sc_cmap (i : ℤ) (E : SymmetricSpectrum) (y : ((trueGroups i).obj (CE K E).obj : Type)) :
    cmap φ i E (sc K i E y) = sc K' i E ((trueGroups i).map (cofRep.map φ ▷ cofRep.obj E) y) := by
  rw [← sc_apply, ← sc_apply]
  have e : (trueGroups i).map (cofRepπ.app K ▷ cofRep.obj E) ≫ (trueGroups i).map (φ ▷ cofRep.obj E) =
      (trueGroups i).map (cofRep.map φ ▷ cofRep.obj E) ≫ (trueGroups i).map (cofRepπ.app K' ▷ cofRep.obj E) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← comp_whiskerRight, ← comp_whiskerRight]
    congr 2
    exact (cofRepπ.naturality φ).symm
  exact ConcreteCategory.congr_hom e y

omit [MonObj K] [MonObj K'] in
set_option backward.isDefEq.respectTransparency true in
theorem qφ_whisker_hom (E : SymmetricSpectrum) : (qφ φ ▷ Kq E).hom = cofRep.map φ ▷ cofRep.obj E := by
  rw [CofBdry.whiskerRight_hom, cofHom_hom]

theorem toH_cmap (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) :
    toH K' i (cmap φ i E x) = pmap i (cofibrantToMonoidalHo.map (qφ φ ▷ Kq E)) (toH K i x) := by
  unfold toH
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq, Φ0_natural, AddEquiv.apply_symm_apply, qφ_whisker_hom]
  obtain ⟨y, rfl⟩ := (sc K i E).surjective x
  rw [AddEquiv.symm_apply_apply, sc_cmap]
  rfl

/-- **The `H`-classes of `φ_* x`.** -/
theorem hat_cmap (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) :
    hat K' i (cmap φ i E x) = pmap i (cofibrantToMonoidalHo.map (qφ φ) ▷ ob (Kq E)) (hat K i x) := by
  have hμ := μI_natural (qφ φ) (𝟙 (Kq E))
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at hμ
  have h2 : cofibrantToMonoidalHo.map (qφ φ ▷ Kq E) ≫ (μI (Kq K') (Kq E)).inv =
      (μI (Kq K) (Kq E)).inv ≫ cofibrantToMonoidalHo.map (qφ φ) ▷ ob (Kq E) := by
    rw [Iso.comp_inv_eq]
    exact ((Iso.eq_inv_comp _).2 hμ.symm).trans (Category.assoc _ _ _).symm
  unfold hat
  rw [toH_cmap, ← pmap_comp, h2, pmap_comp]

/-- `bdryM` is natural in the coefficient factor. -/
theorem bdryM_whiskerRight (i : ℤ) {M M' Z X : H} (u : M ⟶ M') (δ : Z ⟶ hoD.L ⊗ X) (w : piH (i + 1) (M ⊗ Z)) :
    bdryM i M' δ (pmap (i + 1) (u ▷ Z) w) = pmap i (u ▷ X) (bdryM i M δ w) := by
  unfold bdryM
  rw [← bdry_pre, ← bdry_natural]
  congr 1
  rw [← whisker_exchange_assoc, eM_natural_left]
  simp only [Category.assoc]

/-- **Change of coefficients commutes with every homology boundary.** -/
theorem cmap_hbdry (i : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Kq E') ⟶ hoD.L ⊗ ob (Kq E)) (x : hom K (i + 1) E') :
    cmap φ i E (hbdry K i δ x) = hbdry K' i δ (cmap φ (i + 1) E' x) := by
  apply (hat_bijective K' i E).1
  rw [hat_cmap, hat_hbdry, hat_hbdry, hat_cmap, bdryM_whiskerRight]

/-! ### Strict coefficient classes -/

attribute [local instance] stableModelStructure

theorem coef_cls (g : 𝟙_ SymmetricSpectrum ⟶ K) :
    (trueGroups 0).map φ (cls g) = cls (g ≫ φ) := clsM_map g φ

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
