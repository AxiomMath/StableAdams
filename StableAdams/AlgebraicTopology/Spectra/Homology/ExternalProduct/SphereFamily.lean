module

public import StableAdams.AlgebraicTopology.Spectra.StableHomotopyCategory.SphereFamily.InvertibleObject

@[expose] public section

/-!
# The graded external product of maps out of the sphere family

For `D : InvData C` and maps `x : S i ⟶ X`, `y : S j ⟶ Y`:

* **`prodh i j k h x y = ε i j ≫ (x ⊗ y) : S k ⟶ X ⊗ Y`** (`i + j = k`), **`prodh_natural`**;
* **`prodh_unit_left`**: the unit `𝟙 : S 0 ⟶ 𝟙` (`one`) is a left unit up to the left unitor;
* `ι : S 1 ⟶ L` and **`prodh_ι`**: the product with `ι` is the shift `θ ≫ L ◁ x`;
* **`prodh_assoc_ι`**: `ι ⊠ (x ⊠ y) = (ι ⊠ x) ⊠ y` (through `α`).
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace InvData

variable (D : InvData C)

/-- **The graded external product of maps.** -/
def prodh (i j k : ℤ) (h : i + j = k) {X Y : C} (x : D.S i ⟶ X) (y : D.S j ⟶ Y) : D.S k ⟶ X ⊗ Y :=
  (D.εh i j k h).hom ≫ (x ⊗ₘ y)

theorem prodh_natural (i j k : ℤ) (h : i + j = k) {X Y X' Y' : C} (x : D.S i ⟶ X) (y : D.S j ⟶ Y)
    (f : X ⟶ X') (g : Y ⟶ Y') : D.prodh i j k h (x ≫ f) (y ≫ g) = D.prodh i j k h x y ≫ (f ⊗ₘ g) := by
  simp [prodh, ← tensorHom_comp_tensorHom]

/-- The unit of degree zero. -/
def one : D.S 0 ⟶ 𝟙_ C := 𝟙 (𝟙_ C)

theorem prodh_unit_left (j : ℤ) {Y : C} (y : D.S j ⟶ Y) :
    D.prodh 0 j j (by omega) D.one y = y ≫ (λ_ Y).inv := by
  unfold prodh one
  rw [D.ε_zero]
  change (𝟙 (D.S j) ≫ (λ_ (D.S j)).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ y) = _
  rw [Category.id_comp, id_tensorHom, leftUnitor_inv_naturality]

/-- The class of `L` in degree one. -/
def ι : D.S 1 ⟶ D.L := (ρ_ D.L).hom

theorem εh_cast_left {i i' : ℤ} (hi : i = i') (j k : ℤ) (h : i + j = k) (h' : i' + j = k) :
    (D.εh i' j k h').hom = (D.εh i j k h).hom ≫ eqToHom (congrArg D.S hi) ▷ D.S j := by
  subst hi; simp

theorem θh_reindex {q q' : ℤ} (hq : q = q') (k : ℤ) (h : q + 1 = k) (h' : q' + 1 = k) :
    (D.θh q k h).hom ≫ D.L ◁ eqToHom (congrArg D.S hq) = (D.θh q' k h').hom := by
  subst hq; simp

theorem θh_zero_inv (k : ℤ) (h : 0 + 1 = k) :
    (D.θh 0 k h).inv = eqToHom (show D.L ⊗ D.S 0 = D.S k by subst h; rfl) := by
  subst h
  dsimp only [θh, θ, Iso.trans_inv, eqToIso]
  exact eqToHom_trans _ _

theorem ι_lam {A X : C} (x : A ⟶ X) (hS : D.L ⊗ D.S 0 = D.S 1) :
    D.L ◁ D.lamS A ≫ (α_ D.L (D.S 0) A).inv ≫ eqToHom hS ▷ A ≫ (D.ι ⊗ₘ x) = D.L ◁ x := by
  unfold lamS ι
  exact (by
    rw [tensorHom_def, triangle_assoc_comp_left_inv_assoc, id_whiskerRight, Category.id_comp,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] :
    D.L ◁ (λ_ A).inv ≫ (α_ D.L (𝟙_ C) A).inv ≫ 𝟙 (D.L ⊗ 𝟙_ C) ▷ A ≫ ((ρ_ D.L).hom ⊗ₘ x) = D.L ◁ x)

/-- **The product with `ι` is the shift.** -/
theorem prodh_ι (i : ℤ) {X : C} (x : D.S i ⟶ X) :
    D.prodh 1 i (i + 1) (by omega) D.ι x = (D.θh i (i + 1) rfl).hom ≫ D.L ◁ x := by
  unfold prodh
  rw [D.εh_cast_left (show (0 : ℤ) + 1 = 1 by omega) i (i + 1) (by omega), D.ε_succ 0 i (i + 1) (by omega),
    D.ε_zero i (0 + i) rfl, D.θh_zero_inv]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, eqToHom_trans]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, D.ι_lam,
    reassoc_of% (D.θh_reindex (by omega : 0 + i = i) (i + 1) (by omega) rfl)]

/-- **Associativity with `ι`**: `ι ⊠ (x ⊠ y) = (ι ⊠ x) ⊠ y`. -/
theorem prodh_assoc_ι (i j : ℤ) {X Y : C} (x : D.S i ⟶ X) (y : D.S j ⟶ Y) :
    D.prodh 1 (i + j) (i + j + 1) (by omega) D.ι (D.prodh i j (i + j) rfl x y) ≫ (α_ D.L X Y).inv =
      D.prodh (i + 1) j (i + j + 1) (by omega) (D.prodh 1 i (i + 1) (by omega) D.ι x) y := by
  rw [D.prodh_ι, D.prodh_ι]
  unfold prodh
  rw [D.ε_succ i j (i + j + 1) (by omega)]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  congr 2
  simp [tensorHom_def]

end InvData

end StableAdams.AlgebraicPermutativeCategories.CoefProduct
