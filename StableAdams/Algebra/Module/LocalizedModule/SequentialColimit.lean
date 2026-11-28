module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Module.LocalizedModule.Basic

@[expose] public section

/-!
# Sequential colimits along an endomorphism are localizations at `X`

For `R`-linear `φ : M → M`, `ψ : N → N` and an intertwiner `u` (`u ∘ φ = ψ ∘ u`):

* `intertwineX u hu : AEval' φ →ₗ[R[X]] AEval' ψ`, `u` as a map of `R[X]`-modules (`X` acting by `φ`, `ψ`);
* **`isLocalizedModule_X`**: if `ψ` is bijective, every `y` has `ψ^k y = u x` for some `k, x`, and `u x = u x'`
  forces `φ^k x = φ^k x'` for some `k` (the two halves of "`N` is the colimit of `M →φ M →φ ⋯`"), then
  `u` is the localization of `M` at the powers of `X` — i.e. `N ≅ M[φ⁻¹]` with unit `u`, and the universal
  property `IsLocalizedModule.lift` holds.
-/

open Polynomial Module

namespace StableAdams.ConnectiveComplexKTheory.KGeom.SeqLoc

variable {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {φ : M →ₗ[R] M} {ψ : N →ₗ[R] N} (u : M →ₗ[R] N) (hu : u ∘ₗ φ = ψ ∘ₗ u)

include hu in
theorem u_pow_apply (k : ℕ) (x : M) : u ((φ ^ k) x) = (ψ ^ k) (u x) := by
  rw [Module.End.pow_apply, Module.End.pow_apply]
  exact (Function.Semiconj.iterate_right (fun y => LinearMap.congr_fun hu y) k) x

include hu in
theorem u_aeval_apply (p : R[X]) (x : M) : u (aeval φ p x) = aeval ψ p (u x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      u_pow_apply u hu]

/-- An intertwiner as a map of `R[X]`-modules. -/
noncomputable def intertwineX : AEval' φ →ₗ[R[X]] AEval' ψ where
  toFun m := AEval'.of ψ (u ((AEval'.of φ).symm m))
  map_add' a b := by simp only [map_add]
  map_smul' p m := by
    obtain ⟨x, rfl⟩ := (AEval'.of φ).surjective m
    rw [← AEval.of_aeval_smul, RingHom.id_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      ← AEval.of_aeval_smul]
    exact congrArg (AEval'.of ψ) (u_aeval_apply u hu p x)

theorem intertwineX_of (x : M) : intertwineX u hu (AEval'.of φ x) = AEval'.of ψ (u x) := by
  change AEval'.of ψ (u ((AEval'.of φ).symm (AEval'.of φ x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem X_pow_smul_of' {P : Type} [AddCommGroup P] [Module R P] (χ : P →ₗ[R] P) (k : ℕ) (y : P) :
    (X ^ k : R[X]) • AEval'.of χ y = AEval'.of χ ((χ ^ k) y) :=
  AEval'.X_pow_smul_of χ y k

/-- **The sequential-colimit localization universal property.** -/
theorem isLocalizedModule_X (hψ : Function.Bijective ψ) (hsurj : ∀ y, ∃ k x, (ψ ^ k) y = u x)
    (hinj : ∀ x x', u x = u x' → ∃ k, (φ ^ k) x = (φ ^ k) x') :
    IsLocalizedModule (Submonoid.powers (X : R[X])) (intertwineX u hu) where
  map_units := by
    rintro ⟨_, k, rfl⟩
    rw [Module.End.isUnit_iff]
    have : ⇑(algebraMap R[X] (Module.End R[X] (AEval' ψ)) (X ^ k)) =
        AEval'.of ψ ∘ (ψ ^ k) ∘ (AEval'.of ψ).symm := by
      funext m
      obtain ⟨y, rfl⟩ := (AEval'.of ψ).surjective m
      rw [Module.algebraMap_end_apply, X_pow_smul_of']
      simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
    rw [this, Module.End.coe_pow]
    exact (AEval'.of ψ).bijective.comp ((hψ.iterate k).comp (AEval'.of ψ).symm.bijective)
  surj y := by
    obtain ⟨y₀, rfl⟩ := (AEval'.of ψ).surjective y
    obtain ⟨k, x, hx⟩ := hsurj y₀
    refine ⟨(AEval'.of φ x, ⟨X ^ k, k, rfl⟩), ?_⟩
    change (X ^ k : R[X]) • AEval'.of ψ y₀ = intertwineX u hu (AEval'.of φ x)
    rw [X_pow_smul_of', intertwineX_of, hx]
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨a, rfl⟩ := (AEval'.of φ).surjective x₁
    obtain ⟨b, rfl⟩ := (AEval'.of φ).surjective x₂
    rw [intertwineX_of, intertwineX_of] at h
    obtain ⟨k, hk⟩ := hinj a b ((AEval'.of ψ).injective h)
    refine ⟨⟨X ^ k, k, rfl⟩, ?_⟩
    change (X ^ k : R[X]) • AEval'.of φ a = (X ^ k : R[X]) • AEval'.of φ b
    rw [X_pow_smul_of', X_pow_smul_of', hk]

end StableAdams.ConnectiveComplexKTheory.KGeom.SeqLoc
