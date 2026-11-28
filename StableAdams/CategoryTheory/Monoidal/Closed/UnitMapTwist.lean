module

public import StableAdams.CategoryTheory.Monoidal.Closed.InternalHomTensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The twist between `r_{[A,Z]}` and `[A, r_Z]` (generic braided monoidal closed category)

For `g : A ⟶ 𝟙` and `r_Z := unitHom Z ≫ pre g : Z ⟶ [A, Z]`:

* `phi_pre_right`: naturality of `phi A X Z` in the outer variable `X`;
* `unitHom_phi`: `unitHom [A, Z] ≫ phi A 𝟙 Z = pre ρ_A`;
* `rG_phi`: `r_{[A,Z]} ≫ phi A A Z = pre ((A ◁ g) ≫ ρ_A)`;
* `ihom_rG_phi`: `[A, r_Z] ≫ phi A A Z = pre ((g ▷ A) ≫ λ_A)`;
* **`rG_twist`** (braided): `r_{[A,Z]} ≫ phi A A Z = [A, r_Z] ≫ phi A A Z ≫ pre β_{A,A}`: the two
  maps `[A, Z] ⟶ [A, [A, Z]]` differ by the automorphism of `[A, [A, Z]] ≅ [A ⊗ A, Z]` induced by the
  braiding.
-/

open CategoryTheory MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RTwistGen

open StableAdams.ConnectiveComplexKTheory.SymStab.IhomComp

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

/-- `r_Z = unitHom Z ≫ pre g`. -/
noncomputable def rG {A : C} (g : A ⟶ 𝟙_ C) (Z : C) : Z ⟶ (ihom A).obj Z := unitHom Z ≫ (pre g).app Z

theorem phi_pre_right (A : C) {X X' : C} (f : X' ⟶ X) (Z : C) :
    (pre f).app ((ihom A).obj Z) ≫ phi A X' Z = phi A X Z ≫ (pre (A ◁ f)).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_phi, uncurry_pre_app, uncurry_phi]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    id_tensor_pre_app_comp_ev, MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_middle_assoc]

theorem unitHom_phi (A Z : C) :
    unitHom ((ihom A).obj Z) ≫ phi A (𝟙_ C) Z = (pre (ρ_ A).hom).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_phi, uncurry_pre, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, unitHom, whiskerLeft_curry_ihom_ev_app, triangle_assoc]

theorem rG_phi {A : C} (g : A ⟶ 𝟙_ C) (Z : C) :
    rG g ((ihom A).obj Z) ≫ phi A A Z = (pre ((A ◁ g) ≫ (ρ_ A).hom)).app Z := by
  rw [rG, Category.assoc, phi_pre_right, ← Category.assoc, unitHom_phi, pre_map, NatTrans.comp_app]

theorem ihom_rG_phi {A : C} (g : A ⟶ 𝟙_ C) (Z : C) :
    (ihom A).map (rG g Z) ≫ phi A A Z = (pre ((g ▷ A) ≫ (λ_ A).hom)).app Z := by
  rw [rG, Functor.map_comp, Category.assoc, phi_pre, ← Category.assoc, phi_unit, pre_map,
    NatTrans.comp_app]

/-- **The twist.** -/
theorem rG_twist [BraidedCategory C] {A : C} (g : A ⟶ 𝟙_ C) (Z : C) :
    rG g ((ihom A).obj Z) ≫ phi A A Z =
      (ihom A).map (rG g Z) ≫ phi A A Z ≫ (pre (β_ A A).hom).app Z := by
  rw [rG_phi, ← Category.assoc, ihom_rG_phi, ← NatTrans.comp_app, ← pre_map]
  congr 2
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc,
    braiding_leftUnitor]

end StableAdams.ConnectiveComplexKTheory.SymStab.RTwistGen
