module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
public import StableAdams.CategoryTheory.Monoidal.Closed.UnitMapTwist
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The twist between `r_{R Z}` and `R(r_Z)` for symmetric spectra

`R = F_𝕊(F_1C, -)`, `r_Z = rMap Z : Z ⟶ R Z`. With `phi : R(R Z) ≅ F_𝕊(F_1C ∧ F_1C, Z)`:

* `rMap_eq_rG`: `rMap = rG lam0'`;
* `twist Z : R (R Z) ≅ R (R Z)`: `phi ≫ pre β_{F_1C,F_1C} ≫ phi⁻¹`;
* **`rMap_R_eq`**: `r_{R Z} = R(r_Z) ≫ twist Z`: the two transitions `R Z ⟶ R² Z` of the `R^∞` tower
  differ by the automorphism induced by the symmetry of `F_1C ∧ F_1C`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RTwist

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.IhomComp StableAdams.ConnectiveComplexKTheory.SymStab.RTwistGen

private lemma eq_rG_of_phi {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D] {A : D}
    (g : A ⟶ 𝟙_ D) (Z : D) (f : Z ⟶ (ihom A).obj Z)
    (h : (ihom (𝟙_ D)).map f ≫ phi A (𝟙_ D) Z = (pre ((g ▷ 𝟙_ D) ≫ (λ_ (𝟙_ D)).hom)).app Z) :
    f = rG g Z := by
  have h' : (ihom (𝟙_ D)).map (rG g Z) ≫ phi A (𝟙_ D) Z =
      (pre ((g ▷ 𝟙_ D) ≫ (λ_ (𝟙_ D)).hom)).app Z := by
    rw [rG, Functor.map_comp, Category.assoc, phi_pre, ← Category.assoc, phi_unit, pre_map,
      NatTrans.comp_app]
  have h2 : (ihom (𝟙_ D)).map f = (ihom (𝟙_ D)).map (rG g Z) :=
    (cancel_mono (phi A (𝟙_ D) Z)).mp (h.trans h'.symm)
  rw [← cancel_mono (unitHom ((ihom A).obj Z)), unitHom_natural, h2, ← unitHom_natural]

lemma rMap_eq_rG (Z : SymmetricSpectrum) : rMap Z = rG lam0' Z :=
  eq_rG_of_phi lam0' Z (rMap Z) (pre_comp_eq (𝟙_ SymmetricSpectrum) Z)

-- The conclusion is an application to `s`, `t`, so the kernel compares those and not their components.
private lemma app_comp_eq_id {D : Type*} [Category D] {F : D ⥤ D} (s t : F ⟶ F) (h : s ≫ t = 𝟙 F)
    (Z : D) : id (fun s t : F ⟶ F => s.app Z ≫ t.app Z = 𝟙 (F.obj Z)) s t := by
  change s.app Z ≫ t.app Z = 𝟙 (F.obj Z)
  rw [← NatTrans.comp_app, h, NatTrans.id_app]

/-- `pre β_{F_1C,F_1C}` as an automorphism of `F_𝕊(F_1C ∧ F_1C, Z)`. -/
def preBraid (Z : SymmetricSpectrum) : (ihom (F1C ⊗ F1C)).obj Z ≅ (ihom (F1C ⊗ F1C)).obj Z where
  hom := (pre (β_ F1C F1C).hom).app Z
  inv := (pre (β_ F1C F1C).inv).app Z
  hom_inv_id := app_comp_eq_id _ _ (by rw [← pre_map, Iso.inv_hom_id, pre_id]) Z
  inv_hom_id := app_comp_eq_id _ _ (by rw [← pre_map, Iso.hom_inv_id, pre_id]) Z

/-- The twist automorphism of `R (R Z)`. -/
def twist (Z : SymmetricSpectrum) : (ihom F1C).obj ((ihom F1C).obj Z) ≅ (ihom F1C).obj ((ihom F1C).obj Z) :=
  asIso (phi F1C F1C Z) ≪≫ preBraid Z ≪≫ (asIso (phi F1C F1C Z)).symm

private lemma twist_aux {D : Type*} [Category D] {X Y W : D} (r r' : X ⟶ Y) (φ : Y ⟶ W) [IsIso φ]
    (B : W ≅ W) (b : W ⟶ W) (t : Y ≅ Y) (ht : t = asIso φ ≪≫ B ≪≫ (asIso φ).symm) (hB : B.hom = b)
    (h : r ≫ φ = r' ≫ φ ≫ b) : r = r' ≫ t.hom := by
  subst ht hB
  rw [← cancel_mono φ, h]
  simp

/-- **`r_{R Z} = R(r_Z) ≫ twist Z`.** -/
theorem rMap_R_eq (Z : SymmetricSpectrum) :
    rMap ((ihom F1C).obj Z) = (ihom F1C).map (rMap Z) ≫ (twist Z).hom := by
  have hB : (preBraid Z).hom = (pre (β_ F1C F1C).hom).app Z := by
    unfold preBraid
    with_reducible refine congrArg (fun t : ihom (F1C ⊗ F1C) ⟶ ihom (F1C ⊗ F1C) => NatTrans.app t Z) ?_
    with_reducible rfl
  refine twist_aux _ _ (phi F1C F1C Z) (preBraid Z) _ (twist Z) rfl hB ?_
  rw [rMap_eq_rG, rMap_eq_rG]
  exact rG_twist lam0' Z

end StableAdams.ConnectiveComplexKTheory.SymStab.RTwist
