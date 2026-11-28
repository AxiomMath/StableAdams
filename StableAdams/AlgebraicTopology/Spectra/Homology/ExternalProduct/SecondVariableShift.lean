module

public import Mathlib.Algebra.Ring.NegOnePow
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomotopyGroups
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Biadditive
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integer linearity of the shift and the twisted double shift

* `eMi M L X : L ⊗ (M ⊗ X) ⟶ M ⊗ (L ⊗ X)`, the inverse of `eM`, in a symmetric monoidal category;
* `ext_zsmul_right`: the external product `ext` is `ℤ`-linear in its second variable; hence so is
  the shift `σ` (`σ_zsmul`);
* `sg i`: the sign `(-1)^i`;
* `T i Z : π_{i+1}(L ⊗ Z) → π_{i+2}(L ⊗ (L ⊗ Z))`: the shift `σ` followed by the symmetry
  `β_{L,L} ▷ Z` of the two copies of `L`, conjugated by the associator.
-/

open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The inverse of `eM`: `L ⊗ (M ⊗ X) ⟶ M ⊗ (L ⊗ X)`. -/
abbrev eMi (M L X : C) : L ⊗ (M ⊗ X) ⟶ M ⊗ (L ⊗ X) := (α_ L M X).inv ≫ (β_ L M).hom ▷ X ≫ (α_ M L X).hom

end Generic

namespace Ho

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.MonoidalStableHomotopyCategory

theorem ext_zsmul_right (i j k : ℤ) (h : i + j = k) {X Y : H} (n : ℤ) (x : piH i X) (y : piH j Y) :
    ext i j k h x (n • y) = n • ext i j k h x y := by
  obtain ⟨X0, rfl⟩ : ∃ X0, X = ob X0 := ⟨_, rfl⟩
  obtain ⟨Y0, rfl⟩ : ∃ Y0, Y = ob Y0 := ⟨_, rfl⟩
  let f : piH j (ob Y0) →+ piH k (ob X0 ⊗ ob Y0) :=
    AddMonoidHom.mk' (fun y => ext i j k h x y) (fun a b => ext_add_right i j k h X0 Y0 x a b)
  exact map_zsmul f n y

theorem σ_zsmul (i : ℤ) {X : H} (n : ℤ) (x : piH i X) : σ i (n • x) = n • σ i x :=
  ext_zsmul_right 1 i (i + 1) (by omega) n ιH x

/-- The sign `(-1)^i`. -/
abbrev sg (i : ℤ) : ℤ := (Int.negOnePow i : ℤ)

/-- `v ↦ α_*((β_{L,L} ▷ Z)_*(α⁻¹_*(σ v)))`. -/
def T (i : ℤ) (Z : H) (v : piH (i + 1) (hoD.L ⊗ Z)) : piH (i + 1 + 1) (hoD.L ⊗ (hoD.L ⊗ Z)) :=
  pmap (i + 1 + 1) (α_ hoD.L hoD.L Z).hom (pmap (i + 1 + 1) ((β_ hoD.L hoD.L).hom ▷ Z)
    (pmap (i + 1 + 1) (α_ hoD.L hoD.L Z).inv (σ (i + 1) v)))

end Ho

end StableAdams.AlgebraicPermutativeCategories.CoefProduct
