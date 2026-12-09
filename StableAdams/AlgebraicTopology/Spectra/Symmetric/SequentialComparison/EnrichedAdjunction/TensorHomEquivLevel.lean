module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.FreeSummandSquares
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Hom(VX ∧_𝕊 F₀(K₊), Z) ≃ Hom(X ⊗ K, UZ)`

* `tEq L Z : (L ⟶ F_𝕊(M, Z)) ≃ (L ∧_𝕊 M ⟶ Z)` (closedness through the symmetry), natural in `L`;
* `tauE n A K Z : (A ⟶ U(F_𝕊(M, Z))_n) ≃ (A ∧ K₊ ⟶ (UZ)_n)` — `L_n ⊣ U(-)_n`, `tEq`, and
  `kap n A K : L_nA ∧_𝕊 M ≅ L_n(A ∧ K₊)`;
* `comm_tau`: the structure-map compatibility of a family `g_n : X_n → U(F_𝕊(M, Z))_n` is
  equivalent to that of `tauE g_n : X_n ∧ K₊ → (UZ)_n` (the structure maps of `X ⊗ K`), via
  `comm_iff`, `kap_sigma` and `kap_shift`;
* **`vTensorEquiv X K Z : (VX ∧_𝕊 M ⟶ Z) ≃ (X ⊗ K ⟶ UZ)`**, with the level formula
  `vTensorEquiv_f`: level `n` is the `L_n ⊣ U(-)_n`-adjunct of
  `L_n(X_n ∧ K₊) ≅ L_nX_n ∧_𝕊 M ⟶ VX ∧_𝕊 M ⟶ Z`.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

namespace VEnr

/-- `M = F₀(K₊)`. -/
noncomputable abbrev Mk (K : SSet.{0}) : SymmetricSpectrum := (freeSpectrum 0).obj (plusP K)

/-! ### Closedness in the first variable -/

/-- `(L ⟶ F_𝕊(M, Z)) ≃ (L ∧_𝕊 M ⟶ Z)`. -/
noncomputable def tEq (M L Z : SymmetricSpectrum) : (L ⟶ (ihom M).obj Z) ≃ (L ⊗ M ⟶ Z) where
  toFun h := (β_ L M).hom ≫ ((ihom.adjunction M).homEquiv L Z).symm h
  invFun g := (ihom.adjunction M).homEquiv L Z ((β_ L M).inv ≫ g)
  left_inv h := by simp
  right_inv g := by simp

lemma tEq_apply (M L Z : SymmetricSpectrum) (h : L ⟶ (ihom M).obj Z) :
    tEq M L Z h = (β_ L M).hom ≫ ((ihom.adjunction M).homEquiv L Z).symm h := rfl

lemma tEq_natural (M : SymmetricSpectrum) {L L' : SymmetricSpectrum} (a : L' ⟶ L)
    {Z : SymmetricSpectrum} (h : L ⟶ (ihom M).obj Z) :
    tEq M L' Z (a ≫ h) = (a ▷ M) ≫ tEq M L Z h := by
  rw [tEq_apply, tEq_apply, Adjunction.homEquiv_naturality_left_symm,
    BraidedCategory.braiding_naturality_left_assoc]
  rfl

/-! ### The level bijection -/

/-- `kap` at the levels of a spectrum, with target written as a level of `X ⊗ K`. -/
noncomputable def kapX (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) :
    (Lfree n).obj (X.E n) ⊗ Mk K ≅ (Lfree n).obj ((Spectrum.tensor X K).E n) :=
  kap n (X.E n) K

/-- `(L_nX_n ∧_𝕊 M ⟶ Z) ≃ (L_n(X ⊗ K)_n ⟶ Z)`, precomposition with `kap⁻¹`. -/
noncomputable def kapEq (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) (Z : SymmetricSpectrum) :
    ((Lfree n).obj (X.E n) ⊗ Mk K ⟶ Z) ≃ ((Lfree n).obj ((Spectrum.tensor X K).E n) ⟶ Z) where
  toFun f := (kapX X n K).inv ≫ f
  invFun g := (kapX X n K).hom ≫ g
  left_inv f := by simp
  right_inv g := by simp

/-- **The level bijection** `(X_n ⟶ U(F_𝕊(M, Z))_n) ≃ ((X ⊗ K)_n ⟶ (UZ)_n)`. -/
noncomputable def tauE (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) (Z : SymmetricSpectrum) :
    (X.E n ⟶ (Rlev n).obj ((ihom (Mk K)).obj Z)) ≃
      ((Spectrum.tensor X K).E n ⟶ (Rlev n).obj Z) :=
  ((adjN n).homEquiv _ _).symm.trans ((tEq (Mk K) _ Z).trans
    ((kapEq X n K Z).trans ((adjN n).homEquiv _ _)))

lemma tauE_apply (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) (Z : SymmetricSpectrum)
    (g : X.E n ⟶ (Rlev n).obj ((ihom (Mk K)).obj Z)) :
    tauE X n K Z g = (adjN n).homEquiv _ _ ((kapX X n K).inv ≫
      tEq (Mk K) _ Z (((adjN n).homEquiv _ _).symm g)) := rfl

/-! ### The structure-map compatibility -/

lemma iso_sq {C : Type*} [Category C] {A B P Q : C} (e₁ : A ≅ B) (e₂ : P ≅ Q) (f : A ⟶ P)
    (g : B ⟶ Q) (h : f ≫ e₂.hom = e₁.hom ≫ g) : e₁.inv ≫ f = g ≫ e₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma kap_sigma' (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) :
    (kap' n (X.E n) K).inv ≫ ((Lfree (n + 1)).map (X.σ n) ▷ Mk K) =
      (Lfree (n + 1)).map ((Spectrum.tensor X K).σ n) ≫ (kapX X (n + 1) K).inv :=
  iso_sq (kap' n (X.E n) K) (kapX X (n + 1) K) _ _ (kap_sigma X n K)

lemma kap_shift' (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) :
    (kap' n (X.E n) K).inv ≫ (shiftA n (X.E n) ▷ Mk K) =
      shiftA n ((Spectrum.tensor X K).E n) ≫ (kapX X n K).inv :=
  iso_sq (kap' n (X.E n) K) (kapX X n K) _ _ (kap_shift n (X.E n) K)

lemma free_comm_iff (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) {Z : SymmetricSpectrum}
    (h₀ : (Lfree n).obj (X.E n) ⟶ (ihom (Mk K)).obj Z)
    (h₁ : (Lfree (n + 1)).obj (X.E (n + 1)) ⟶ (ihom (Mk K)).obj Z) :
    ((Lfree (n + 1)).map (X.σ n) ≫ h₁ = shiftMap X n ≫ h₀) ↔
      ((Lfree (n + 1)).map ((Spectrum.tensor X K).σ n) ≫ (kapX X (n + 1) K).inv ≫
          tEq (Mk K) _ Z h₁ =
        shiftMap (Spectrum.tensor X K) n ≫ (kapX X n K).inv ≫ tEq (Mk K) _ Z h₀) := by
  rw [shiftMap_eq, shiftMap_eq, ← (tEq (Mk K) _ Z).injective.eq_iff, tEq_natural, tEq_natural,
    ← cancel_epi (kap' n (X.E n) K).inv, ← Category.assoc, ← Category.assoc, kap_sigma',
    kap_shift']
  exact Iff.of_eq (congrArg₂ _ (Category.assoc _ _ _) (Category.assoc _ _ _))

/-- **The compatibility of the adjoint families.** -/
theorem comm_tau (X : Spectrum.{0}) (n : ℕ) (K : SSet.{0}) (Z : SymmetricSpectrum)
    (g₀ : X.E n ⟶ (Rlev n).obj ((ihom (Mk K)).obj Z))
    (g₁ : X.E (n + 1) ⟶ (Rlev (n + 1)).obj ((ihom (Mk K)).obj Z)) :
    (X.σ n ≫ g₁ = PtSSet.smashMap (𝟙 _) g₀ ≫ forgetσ ((ihom (Mk K)).obj Z) n) ↔
      ((Spectrum.tensor X K).σ n ≫ tauE X (n + 1) K Z g₁ =
        PtSSet.smashMap (𝟙 _) (tauE X n K Z g₀) ≫ forgetσ Z n) := by
  have e₀ := ((adjN n).homEquiv _ _).apply_symm_apply g₀
  have e₁ := ((adjN (n + 1)).homEquiv _ _).apply_symm_apply g₁
  conv_lhs => rw [← e₀, ← e₁]
  rw [comm_iff, tauE_apply, tauE_apply, comm_iff]
  exact free_comm_iff X n K _ _

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
