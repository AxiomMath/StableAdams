module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Internal hom of a tensor (generic monoidal closed category)

* `phi A X Z : [X, [A, Z]] ⟶ [A ⊗ X, Z]` and its inverse `psi` (`phi_psi`, `psi_phi`);
* `phi_pre`: naturality in `A` along `pre`: `[X, pre f] ≫ phi = phi ≫ pre (f ▷ X)`;
* `unitHom Z = curry λ : Z ⟶ [𝟙, Z]`, an isomorphism (`unitHomInv`), natural (`unitHom_natural`);
* `phi_unit`: `[X, unitHom] ≫ phi = pre λ_X`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab.IhomComp

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

/-- `[X, [A, Z]] ⟶ [A ⊗ X, Z]`. -/
noncomputable def phi (A X Z : C) : (ihom X).obj ((ihom A).obj Z) ⟶ (ihom (A ⊗ X)).obj Z :=
  curry ((α_ A X _).hom ≫ A ◁ (ihom.ev X).app ((ihom A).obj Z) ≫ (ihom.ev A).app Z)

lemma uncurry_phi (A X Z : C) :
    uncurry (phi A X Z) = (α_ A X _).hom ≫ A ◁ (ihom.ev X).app ((ihom A).obj Z) ≫ (ihom.ev A).app Z :=
  uncurry_curry _

/-- Naturality of `phi` in `A` along `pre`. -/
theorem phi_pre {A A' : C} (f : A' ⟶ A) (X Z : C) :
    (ihom X).map ((pre f).app Z) ≫ phi A' X Z = phi A X Z ≫ (pre (f ▷ X)).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_phi, uncurry_phi]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  rfl

/-- `[A ⊗ X, Z] ⟶ [X, [A, Z]]`. -/
noncomputable def psi (A X Z : C) : (ihom (A ⊗ X)).obj Z ⟶ (ihom X).obj ((ihom A).obj Z) :=
  curry (curry ((α_ A X _).inv ≫ (ihom.ev (A ⊗ X)).app Z))

theorem psi_phi (A X Z : C) : psi A X Z ≫ phi A X Z = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_phi, uncurry_id_eq_ev, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    show X ◁ psi A X Z ≫ (ihom.ev X).app _ = uncurry (psi A X Z) from (uncurry_eq _).symm,
    psi, uncurry_curry, ← uncurry_eq, uncurry_curry, Iso.hom_inv_id_assoc]

theorem phi_psi (A X Z : C) : phi A X Z ≫ psi A X Z = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_id_eq_ev, psi, uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, associator_inv_naturality_right_assoc, ← uncurry_eq,
    uncurry_phi, Iso.inv_hom_id_assoc, uncurry_eq]

instance (A X Z : C) : IsIso (phi A X Z) := ⟨⟨psi A X Z, phi_psi A X Z, psi_phi A X Z⟩⟩

/-- `Z ⟶ [𝟙, Z]`. -/
noncomputable def unitHom (Z : C) : Z ⟶ (ihom (𝟙_ C)).obj Z := curry (λ_ Z).hom

/-- `[𝟙, Z] ⟶ Z`. -/
noncomputable def unitHomInv (Z : C) : (ihom (𝟙_ C)).obj Z ⟶ Z := (λ_ _).inv ≫ (ihom.ev (𝟙_ C)).app Z

theorem unitHom_inv (Z : C) : unitHom Z ≫ unitHomInv Z = 𝟙 Z := by
  rw [unitHomInv, unitHom, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    whiskerLeft_curry_ihom_ev_app, Iso.inv_hom_id]

theorem inv_unitHom (Z : C) : unitHomInv Z ≫ unitHom Z = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_natural_left, unitHom, uncurry_curry, unitHomInv, leftUnitor_naturality,
    Iso.hom_inv_id_assoc, uncurry_id_eq_ev]

instance (Z : C) : IsIso (unitHom Z) := ⟨⟨unitHomInv Z, unitHom_inv Z, inv_unitHom Z⟩⟩

theorem unitHom_natural {X Y : C} (f : X ⟶ Y) :
    f ≫ unitHom Y = unitHom X ≫ (ihom (𝟙_ C)).map f := by
  rw [unitHom, unitHom, ← curry_natural_left, ← curry_natural_right, leftUnitor_naturality]

theorem phi_unit (X Z : C) :
    (ihom X).map (unitHom Z) ≫ phi (𝟙_ C) X Z = (pre (λ_ X).hom).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_phi, uncurry_pre, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality, MonoidalCategory.whiskerLeft_comp_assoc,
    ← uncurry_eq, unitHom, uncurry_curry, leftUnitor_naturality]
  simp

end StableAdams.ConnectiveComplexKTheory.SymStab.IhomComp
