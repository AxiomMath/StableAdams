module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomotopyGroups
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shift and first-variable boundary of the external product in `H`

In `H = SpectralMonoidalHo` with the actual sphere family `hoD` (`L = [F₀S¹]`) and the shift
`σ i : π_i X → π_{i+1} (L ⊗ X)` (`ext` with the generator `ιH`):

* `σinv`, the inverse of `σ` (`σ_bijective`); **`σ_natural`**;
* **`bdry δ : π_{i+1} Z → π_i X`** for a boundary map `δ : Z ⟶ L ⊗ X` (left suspension, so no sign in the first
  variable): `σ⁻¹ ∘ δ_*`; **`bdry_natural`**;
* **`ext_shift_left`**: `σx × y = α⁻¹(σ(x × y))`;
* **`bdry_ext`**: `∂_{δ ▷ Y ≫ α}(z × y) = (∂_δ z) × y`;
* for an object `M` with any `m : M ⊗ M ⟶ M`, `ΨH m = tensorμ ≫ m ▷ −`, the coefficient boundary
  `bdryM m δ = ∂_{M ◁ δ ≫ e}` (`e : M ⊗ (L ⊗ X) ≅ L ⊗ (M ⊗ X)`, `eM`), and **`bdryM_prod`**:
  `∂(ΨH(z × y)) = ΨH((∂z) × y)`;
* generic: **`eM_tensorμ`**, the symmetric-monoidal coherence behind it.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- `M ⊗ (L ⊗ X) ⟶ L ⊗ (M ⊗ X)`, moving `L` past `M`. -/
abbrev eM (M L X : C) : M ⊗ (L ⊗ X) ⟶ L ⊗ (M ⊗ X) := (α_ M L X).inv ≫ (β_ M L).hom ▷ X ≫ (α_ L M X).hom

/-- **The coherence of moving `L` past the coefficient factor with the middle interchange.** -/
theorem eM_tensorμ (M₁ M₂ L X Y : C) :
    eM M₁ L X ▷ (M₂ ⊗ Y) ≫ (α_ L (M₁ ⊗ X) (M₂ ⊗ Y)).hom ≫ L ◁ tensorμ M₁ X M₂ Y =
      tensorμ M₁ (L ⊗ X) M₂ Y ≫ (M₁ ⊗ M₂) ◁ (α_ L X Y).hom ≫ eM (M₁ ⊗ M₂) L (X ⊗ Y) := by
  symm
  calc _ = 𝟙 _ ⊗≫ M₁ ◁ L ◁ (β_ X M₂).hom ▷ Y ⊗≫ M₁ ◁ ((β_ L M₂).hom ≫ (β_ M₂ L).hom) ▷ X ▷ Y ⊗≫
        (β_ M₁ L).hom ▷ M₂ ▷ X ▷ Y ⊗≫ 𝟙 _ := by
        simp only [eM, tensorμ, BraidedCategory.braiding_tensor_left_hom, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = 𝟙 _ ⊗≫ (((M₁ ⊗ L) ◁ ((β_ X M₂).hom ▷ Y)) ≫ ((β_ M₁ L).hom ▷ ((M₂ ⊗ X) ⊗ Y))) ⊗≫ 𝟙 _ := by
        rw [SymmetricCategory.symmetry]
        monoidal
    _ = 𝟙 _ ⊗≫ (((β_ M₁ L).hom ▷ ((X ⊗ M₂) ⊗ Y)) ≫ ((L ⊗ M₁) ◁ ((β_ X M₂).hom ▷ Y))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [eM, tensorμ, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
        monoidal

theorem eM_natural_left {M M' : C} (m : M' ⟶ M) (L X : C) :
    m ▷ (L ⊗ X) ≫ eM M L X = eM M' L X ≫ L ◁ (m ▷ X) := by
  unfold eM
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle]
  simp only [Category.assoc]

/-- The interchange followed by a multiplication `m`. -/
def ΨH {M : C} (m : M ⊗ M ⟶ M) (X Y : C) : (M ⊗ X) ⊗ (M ⊗ Y) ⟶ M ⊗ (X ⊗ Y) :=
  tensorμ M X M Y ≫ m ▷ (X ⊗ Y)

theorem ΨH_natural_left {M : C} (m : M ⊗ M ⟶ M) {Z X : C} (f : Z ⟶ X) (Y : C) :
    ΨH m Z Y ≫ M ◁ (f ▷ Y) = (M ◁ f) ▷ (M ⊗ Y) ≫ ΨH m X Y := by
  have h := tensorμ_natural (𝟙 M) f (𝟙 M) (𝟙 Y)
  simp only [id_whiskerRight, tensorHom_id, id_tensorHom] at h
  unfold ΨH
  rw [Category.assoc, ← whisker_exchange, ← reassoc_of% h]

/-- **The coefficient boundary coherence.** -/
theorem ΨH_bdry {M : C} (m : M ⊗ M ⟶ M) {L Z X : C} (δ : Z ⟶ L ⊗ X) (Y : C) :
    ΨH m Z Y ≫ M ◁ (δ ▷ Y ≫ (α_ L X Y).hom) ≫ eM M L (X ⊗ Y) =
      (M ◁ δ ≫ eM M L X) ▷ (M ⊗ Y) ≫ (α_ L (M ⊗ X) (M ⊗ Y)).hom ≫ L ◁ ΨH m X Y := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% (ΨH_natural_left m δ Y), comp_whiskerRight,
    Category.assoc]
  congr 1
  unfold ΨH
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% (eM_tensorμ M M L X Y)]
  simp only [Category.assoc]
  congr 1
  rw [← whisker_exchange_assoc, eM_natural_left]
  simp only [eM, Category.assoc]

end Generic

set_option backward.isDefEq.respectTransparency false

namespace Ho

open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

/-- The inverse of the shift. -/
def σinv (i : ℤ) (X : H) : piH (i + 1) (hoD.L ⊗ X) → piH i X :=
  Function.surjInv (σ_bijective i X).2

theorem σinv_σ (i : ℤ) {X : H} (x : piH i X) : σinv i X (σ i x) = x :=
  Function.leftInverse_surjInv (σ_bijective i X) x

theorem σ_σinv (i : ℤ) {X : H} (z : piH (i + 1) (hoD.L ⊗ X)) : σ i (σinv i X z) = z :=
  Function.surjInv_eq (σ_bijective i X).2 z

/-- **Naturality of the shift.** -/
theorem σ_natural (i : ℤ) {X X' : H} (f : X ⟶ X') (x : piH i X) :
    pmap (i + 1) (hoD.L ◁ f) (σ i x) = σ i (pmap i f x) := by
  unfold σ
  have e := ext_natural 1 i (i + 1) (by omega) (𝟙 _) f ιH x
  rw [pmap_id, id_tensorHom] at e
  exact e.symm

/-- **The boundary** of `δ : Z ⟶ L ⊗ X`: `π_{i+1} Z → π_i X`. -/
def bdry (i : ℤ) {Z X : H} (δ : Z ⟶ hoD.L ⊗ X) (z : piH (i + 1) Z) : piH i X := σinv i X (pmap (i + 1) δ z)

theorem σ_bdry (i : ℤ) {Z X : H} (δ : Z ⟶ hoD.L ⊗ X) (z : piH (i + 1) Z) :
    σ i (bdry i δ z) = pmap (i + 1) δ z := σ_σinv i _

/-- **Naturality of the boundary.** -/
theorem bdry_natural (i : ℤ) {Z X X' : H} (δ : Z ⟶ hoD.L ⊗ X) (f : X ⟶ X') (z : piH (i + 1) Z) :
    bdry i (δ ≫ hoD.L ◁ f) z = pmap i f (bdry i δ z) := by
  unfold bdry
  rw [pmap_comp, ← σ_bdry i δ z, σ_natural, σinv_σ, σinv_σ]

theorem bdry_pre (i : ℤ) {Z' Z X : H} (g : Z' ⟶ Z) (δ : Z ⟶ hoD.L ⊗ X) (z : piH (i + 1) Z') :
    bdry i (g ≫ δ) z = bdry i δ (pmap (i + 1) g z) := by
  unfold bdry
  rw [pmap_comp]

/-- **The shift in the first variable.** -/
theorem ext_shift_left (i j : ℤ) {X Y : H} (x : piH i X) (y : piH j Y) :
    ext (i + 1) j (i + j + 1) (by omega) (σ i x) y =
      pmap (i + j + 1) (α_ hoD.L X Y).inv (σ (i + j) (ext i j (i + j) rfl x y)) := by
  unfold σ
  exact (ext_assoc_ι i j x y).symm

theorem ext_left_map (i j k : ℤ) (h : i + j = k) {X X' Y : H} (f : X ⟶ X') (x : piH i X) (y : piH j Y) :
    ext i j k h (pmap i f x) y = pmap k (f ▷ Y) (ext i j k h x y) := by
  have e := ext_natural i j k h f (𝟙 Y) x y
  rwa [pmap_id, tensorHom_id] at e

/-- **The first-variable boundary formula** for the external product. -/
theorem bdry_ext (i j : ℤ) {Z X Y : H} (δ : Z ⟶ hoD.L ⊗ X) (z : piH (i + 1) Z) (y : piH j Y) :
    bdry (i + j) (δ ▷ Y ≫ (α_ hoD.L X Y).hom) (ext (i + 1) j (i + j + 1) (by omega) z y) =
      ext i j (i + j) rfl (bdry i δ z) y := by
  unfold bdry
  rw [pmap_comp, ← ext_left_map, ← σ_bdry i δ z, ext_shift_left, ← pmap_comp, Iso.inv_hom_id, pmap_id]
  rw [σinv_σ, σinv_σ]

/-! ### Coefficients -/

/-- The coefficient boundary of `δ : Z ⟶ L ⊗ X`: `π_{i+1}(M ⊗ Z) → π_i(M ⊗ X)`. -/
def bdryM (i : ℤ) (M : H) {Z X : H} (δ : Z ⟶ hoD.L ⊗ X) (z : piH (i + 1) (M ⊗ Z)) : piH i (M ⊗ X) :=
  bdry i (M ◁ δ ≫ eM M hoD.L X) z

/-- **The first-variable boundary formula for the coefficient product** (for any multiplication `m`). -/
theorem bdryM_prod (i j : ℤ) {M : H} (m : M ⊗ M ⟶ M) {Z X Y : H} (δ : Z ⟶ hoD.L ⊗ X)
    (z : piH (i + 1) (M ⊗ Z)) (y : piH j (M ⊗ Y)) :
    bdryM (i + j) M (δ ▷ Y ≫ (α_ hoD.L X Y).hom) (pmap (i + j + 1) (ΨH m Z Y) (ext (i + 1) j (i + j + 1) (by omega) z y)) =
      pmap (i + j) (ΨH m X Y) (ext i j (i + j) rfl (bdryM i M δ z) y) := by
  unfold bdryM
  rw [← bdry_pre, ΨH_bdry, ← Category.assoc, bdry_natural, bdry_ext]

/-- The desuspension `π_{i+1}(M ⊗ (L ⊗ X)) → π_i(M ⊗ X)`. -/
abbrev desusp (i : ℤ) (M X : H) : piH (i + 1) (M ⊗ (hoD.L ⊗ X)) → piH i (M ⊗ X) := bdryM i M (𝟙 (hoD.L ⊗ X))

theorem σinv_bijective (i : ℤ) (X : H) : Function.Bijective (σinv i X) :=
  ⟨(Function.rightInverse_surjInv (σ_bijective i X).2).injective,
    (Function.leftInverse_surjInv (σ_bijective i X)).surjective⟩

theorem pmap_iso_bijective (q : ℤ) {Y Y' : H} (e : Y ≅ Y') : Function.Bijective (pmap q e.hom) := by
  refine Function.bijective_iff_has_inverse.2 ⟨pmap q e.inv, fun x => ?_, fun x => ?_⟩
  · rw [← pmap_comp, Iso.hom_inv_id, pmap_id]
  · rw [← pmap_comp, Iso.inv_hom_id, pmap_id]

end Ho

end StableAdams.AlgebraicPermutativeCategories.CoefProduct
