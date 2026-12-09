module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Solving `T u = g` from an a priori estimate on test vectors

**`exists_riesz_solution`**: let `ϑ : D → H₁` and `ι : D → H₂` be linear maps from a complex vector
space `D` into inner product spaces, with `H₁` complete. If `‖⟪g, ι f⟫‖ ≤ C ‖ϑ f‖` for all
`f ∈ D`, then there is `u ∈ H₁` with `‖u‖ ≤ C` and `⟪u, ϑ f⟫ = ⟪g, ι f⟫` for all `f ∈ D`.

This is the duality step of Hörmander's L² method (Hörmander, *An introduction to complex analysis
in several variables*, Lemma 4.1.1). With `ϑ` the formal adjoint of `∂̄` on test forms, `u` is a
weak solution of `∂̄u = g` with the norm bound. The functional `ϑ f ↦ ⟪g, ι f⟫` is well defined
and bounded on the range of `ϑ`; extend it by Hahn–Banach and represent it by Riesz.
-/

noncomputable section

open scoped InnerProductSpace

namespace StableAdams.EtaleHomotopyType

namespace L2

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- **Duality: weak solutions from a priori estimates.** -/
theorem exists_riesz_solution (ϑ : D →ₗ[ℂ] H₁) (ι : D →ₗ[ℂ] H₂) (g : H₂) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ f, ‖⟪g, ι f⟫_ℂ‖ ≤ C * ‖ϑ f‖) :
    ∃ u : H₁, ‖u‖ ≤ C ∧ ∀ f, ⟪u, ϑ f⟫_ℂ = ⟪g, ι f⟫_ℂ := by
  set ℓ : D →ₗ[ℂ] ℂ := (innerₛₗ ℂ g).comp ι with hℓ
  have hℓapp : ∀ f, ℓ f = ⟪g, ι f⟫_ℂ := fun f => rfl
  have hker : LinearMap.ker ϑ ≤ LinearMap.ker ℓ := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have := hest f
    rw [hf, norm_zero, mul_zero] at this
    rw [hℓapp]
    exact norm_le_zero_iff.1 this
  set p : Submodule ℂ H₁ := LinearMap.range ϑ
  set lam₀ : p →ₗ[ℂ] ℂ :=
    ((LinearMap.ker ϑ).liftQ ℓ hker).comp ϑ.quotKerEquivRange.symm.toLinearMap
  have hlam₀ : ∀ f, lam₀ ⟨ϑ f, LinearMap.mem_range_self ϑ f⟩ = ℓ f := by
    intro f
    simp only [lam₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have : ϑ.quotKerEquivRange.symm ⟨ϑ f, LinearMap.mem_range_self ϑ f⟩ =
        (LinearMap.ker ϑ).mkQ f := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [this]
    rfl
  have hbound : ∀ y : p, ‖lam₀ y‖ ≤ C * ‖y‖ := by
    rintro ⟨y, f, rfl⟩
    rw [hlam₀, hℓapp]
    exact hest f
  set lamc : StrongDual ℂ p := lam₀.mkContinuous C hbound
  obtain ⟨G, hG, hGn⟩ := exists_extension_norm_eq p lamc
  refine ⟨(InnerProductSpace.toDual ℂ H₁).symm G, ?_, fun f => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hGn]
    exact LinearMap.mkContinuous_norm_le _ hC _
  · rw [InnerProductSpace.toDual_symm_apply]
    have := hG ⟨ϑ f, LinearMap.mem_range_self ϑ f⟩
    simp only at this
    rw [this, LinearMap.mkContinuous_apply, hlam₀, hℓapp]

end L2

end StableAdams.EtaleHomotopyType
