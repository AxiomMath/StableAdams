module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ChangeOfCoefficients
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomologyBoundary
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryCoefficientChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homology boundary is linear

For a fibrant monoid `K`, the action of a strict coefficient class `[g]` is the literal self-map
`λ⁻¹ ≫ g ▷ K ≫ μ` of `K` (`smul_cls`); `Hom.cmap_hbdry` for that self-map gives:

* **`hbdry_smul`**: `∂_δ (a • x) = a • ∂_δ x` for every boundary `δ` and `a : Coef K`;
* `Ho.σ_add`, `Ho.σinv_add`, `Ho.bdryM_add`, `hat_add`, **`hbdry_add`**: additivity.
-/

open CategoryTheory MonoidalCategory MonObj HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge

theorem σ_add (i : ℤ) {X : H} (x y : piH i X) : σ i (x + y) = σ i x + σ i y := by
  obtain ⟨X0, rfl⟩ : ∃ X0, X = ob X0 := ⟨_, rfl⟩
  exact ext_add_right 1 i (i + 1) (by omega) _ X0 ιH x y

theorem σinv_add (i : ℤ) {X : H} (a b : piH (i + 1) (hoD.L ⊗ X)) : σinv i X (a + b) = σinv i X a + σinv i X b := by
  apply (σ_bijective i X).1
  rw [σ_add, σ_σinv, σ_σinv, σ_σinv]

theorem bdryM_add (i : ℤ) (M : H) {Z X : H} (δ : Z ⟶ hoD.L ⊗ X) (w w' : piH (i + 1) (M ⊗ Z)) :
    bdryM i M δ (w + w') = bdryM i M δ w + bdryM i M δ w' := by
  unfold bdryM bdry
  rw [map_add, σinv_add]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

attribute [local instance] stableModelStructure

variable (K : SymmetricSpectrum) [MonObj K] [IsFibrant K]

/-- The self-map of `K` realizing left multiplication by a strict class. -/
abbrev lself (g : 𝟙_ SymmetricSpectrum ⟶ K) : K ⟶ K := (λ_ K).inv ≫ g ▷ K ≫ μ[K]

omit [IsFibrant K] in
theorem smul_cls_cmap (i : ℤ) {E : SymmetricSpectrum} (g : 𝟙_ SymmetricSpectrum ⟶ K) (x : hom K i E) :
    smul K i (cls g) x = cmap (lself K g) i E x := smul_cls K i g x

omit [IsFibrant K] in
theorem hat_add (i : ℤ) {E : SymmetricSpectrum} (x y : hom K i E) : hat K i (x + y) = hat K i x + hat K i y := by
  unfold hat toH
  rw [map_add, map_add, map_add]

omit [IsFibrant K] in
/-- **The homology boundary is additive.** -/
theorem hbdry_add (i : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Kq E') ⟶ hoD.L ⊗ ob (Kq E)) (x y : hom K (i + 1) E') :
    hbdry K i δ (x + y) = hbdry K i δ x + hbdry K i δ y := by
  apply (hat_bijective K i E).1
  rw [hat_add, hat_hbdry, hat_hbdry, hat_hbdry, hat_add, bdryM_add]

/-- **The homology boundary is `Coef K`-linear.** -/
theorem hbdry_smul (i : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Kq E') ⟶ hoD.L ⊗ ob (Kq E)) (a : Coef K)
    (x : hom K (i + 1) E') : hbdry K i δ (smul K (i + 1) a x) = smul K i a (hbdry K i δ x) := by
  obtain ⟨g, rfl⟩ := cls_surjective K a
  rw [smul_cls_cmap, smul_cls_cmap, cmap_hbdry]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
