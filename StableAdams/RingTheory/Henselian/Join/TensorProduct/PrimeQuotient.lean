module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.Join.TensorProduct.Image
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transfer of local integral maps along embeddings

* `transfer_local_integral`: let `ψ : S → Ω` be injective with image in a subring `D`, and
  `g : B → S` with `ψ ∘ g` injective with image `H' ⊆ D`. If `D` is integral over `H'` and
  `H' → D` is local, then `g` is integral and local.
* `tensor_includes_generate`: the images of the two factors generate a tensor product
  `C₁ ⊗[R] C₂` as an `R`-algebra.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing
open scoped TensorProduct

universe u

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {A : Subring Ω}

/-- **Transfer of "local and integral" along an embedding.**  Let `ψ : S → Ω` be injective with image
`D`, and `g : B → S` with `φ = ψ ∘ g` injective, image `H'`.  If `D` is integral over `H'` and
`H' → D` is local, then `g` is integral and local. -/
theorem transfer_local_integral {B S : Type*} [CommRing B] [CommRing S] (ψ : S →+* Ω)
    (hψ : Function.Injective ψ) (g : B →+* S) (hφ : Function.Injective (ψ.comp g))
    {D : Subring Ω} (hD : ∀ y, ψ y ∈ D) (hle : (ψ.comp g).range ≤ D)
    (hint : ∀ x ∈ D, IsIntegral (ψ.comp g).range x)
    (hloc : IsLocalHom (Subring.inclusion hle)) : g.IsIntegral ∧ IsLocalHom g := by
  set φ := ψ.comp g
  let γ : B ≃+* φ.range := rangeEquiv φ hφ
  have hγ : ∀ b, ((γ b : φ.range) : Ω) = φ b := fun _ => rfl
  refine ⟨fun y => ?_, ⟨fun b hb => ?_⟩⟩
  · obtain ⟨p, hpm, hp⟩ := hint _ (hD y)
    refine ⟨p.map (γ.symm : φ.range →+* B), hpm.map _, hψ ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, eval₂_map]
    have : (ψ.comp g).comp (γ.symm : φ.range →+* B) = algebraMap φ.range Ω := by
      ext z
      change φ (γ.symm z) = (z : Ω)
      rw [← hγ, RingEquiv.apply_symm_apply]
    rw [this]; exact hp
  · -- `φ b` is a unit of `D`, hence of `H'`
    have hu : IsUnit (Subring.inclusion hle (γ b)) := by
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hb
      refine isUnit_iff_exists_inv.2 ⟨⟨ψ w, hD w⟩, Subtype.ext ?_⟩
      change φ b * ψ w = 1
      rw [RingHom.comp_apply, ← map_mul, hw, map_one]
    have := isUnit_of_map_unit _ _ hu
    exact (MulEquiv.isUnit_map γ.toMulEquiv).1 this

/-- The two factors generate a tensor product. -/
theorem tensor_includes_generate {R : Type*} [CommRing R] (C₁ C₂ : Type*) [CommRing C₁]
    [CommRing C₂] [Algebra R C₁] [Algebra R C₂] :
    (Algebra.TensorProduct.includeLeft : C₁ →ₐ[R] C₁ ⊗[R] C₂).range ⊔
      (Algebra.TensorProduct.includeRight : C₂ →ₐ[R] C₁ ⊗[R] C₂).range = ⊤ := by
  rw [← Algebra.TensorProduct.productMap_range, eq_top_iff]
  intro z _
  clear ‹z ∈ ⊤›
  induction z using TensorProduct.induction_on with
  | zero => exact Subalgebra.zero_mem _
  | tmul x y =>
    refine ⟨x ⊗ₜ y, ?_⟩
    change Algebra.TensorProduct.productMap _ _ (x ⊗ₜ y) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy

end StableAdams.HenselianJoin
