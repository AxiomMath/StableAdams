module

public import StableAdams.AlgebraicTopology.Localization.Spectra.DetectionCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `M → M ⊗ ℤ_(p)` is the localization at `(p)`

`LAlg p` is `ℤ_(p)` with `Ring.toIntAlgebra`, so that the Mathlib instance
`IsLocalization.tensorProduct_isLocalizedModule` applies to the additive `ℤ`-module structure; **`loc_of_tensor`**:
a map `g` with `ψ (t ⊗ 1) = g t` for some `ψ : M ⊗[ℤ] ℤ_(p) ≃+ N` is `IsLocalizedModule (Sp p)`.
-/

open scoped TensorProduct

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.TensorLoc

open LocCrit

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_(p)` with the `ℤ`-algebra structure `Ring.toIntAlgebra` (whose `ℤ`-module is the additive one). -/
def LAlg : Type := Localization (Sp p)

instance : CommRing (LAlg p) := inferInstanceAs (CommRing (Localization (Sp p)))

instance : Algebra ℤ (LAlg p) := Ring.toIntAlgebra _

/-- The identity, from the localization algebra structure to `Ring.toIntAlgebra`. -/
def eAlg : Localization (Sp p) ≃ₐ[ℤ] LAlg p :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.refl (Localization (Sp p))) fun z =>
    (eq_intCast (algebraMap ℤ (Localization (Sp p))) z).trans (eq_intCast (algebraMap ℤ (LAlg p)) z).symm

instance : IsLocalization (Sp p) (LAlg p) := IsLocalization.isLocalization_of_algEquiv (Sp p) (eAlg p)

/-- The identity `LAlg p ≃ₗ[ℤ] ℤ_(p)`. -/
def idE : LAlg p ≃ₗ[ℤ] StableAdams.ArithmeticFractureSquare.PLocal.R p where
  toFun q := q
  invFun q := q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem mk_loc (M : Type) [AddCommGroup M] : IsLocalizedModule (Sp p) (TensorProduct.mk ℤ (LAlg p) M 1) :=
  inferInstance

/-- A map `g` with `ψ (t ⊗ 1) = g t` for an additive isomorphism `ψ : M ⊗ ℤ_(p) ≃+ N` is the localization at
`(p)` (Mathlib `IsLocalization.tensorProduct_isLocalizedModule`). -/
theorem loc_of_tensor {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →ₗ[ℤ] N)
    (ψ : M ⊗[ℤ] StableAdams.ArithmeticFractureSquare.PLocal.R p ≃+ N) (h : ∀ t, ψ (t ⊗ₜ 1) = g t) : IsLocalizedModule (Sp p) g := by
  let e : LAlg p ⊗[ℤ] M ≃ₗ[ℤ] N := (TensorProduct.congr (idE p) (LinearEquiv.refl ℤ M)).trans
    ((TensorProduct.comm ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) M).trans ψ.toIntLinearEquiv)
  have h1 : IsLocalizedModule (Sp p) (e.toLinearMap ∘ₗ TensorProduct.mk ℤ (LAlg p) M 1) :=
    @IsLocalizedModule.of_linearEquiv _ _ (Sp p) _ _ _ _ _ _ _ _ _ _ e (mk_loc p M)
  have he : e.toLinearMap ∘ₗ TensorProduct.mk ℤ (LAlg p) M 1 = g := LinearMap.ext fun t => h t
  rwa [he] at h1

end StableAdams.AlgebraicPermutativeCategories.RankLocal.TensorLoc
