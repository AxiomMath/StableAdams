module

public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R ⊗`-bijectivity from an extension isomorphism

**`bijective_tens_of_ext`**: if `ψ : A ⊗ ℤ_(p) ≅ B` extends `φ` and `B` is `S`-local (`S = SP p`), then `R ⊗ φ` is
bijective.
-/

open TensorProduct StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib

variable (p : ℕ) [Fact p.Prime]

/-- **From an extension isomorphism to `R ⊗`-bijectivity**: if `ψ : A ⊗ ℤ_(p) ≅ B` extends `φ` and `B` is
`S`-local, then `R ⊗ φ` is bijective (`S = SP p`). -/
theorem bijective_tens_of_ext {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (ψ : Additive G ⊗[ℤ] PLocal.R p ≃+ Additive H)
    (hψ : ∀ t, ψ (t ⊗ₜ 1) = Additive.ofMul (φ (Additive.toMul t)))
    (hH : IsLocalMul (SP p) H) : Function.Bijective (tens (SP p) φ) := by
  have hB := (isLocalMul_iff (SP p) H).1 hH
  letI := LocalizationCalculus.localModule hB
  let Θ : LocalizationCalculus.R (SP p) ⊗[ℤ] Additive G ≃ₗ[ℤ] Additive G ⊗[ℤ] PLocal.R p :=
    (TensorProduct.comm ℤ _ _).trans (LinearEquiv.lTensor (Additive G) (eP p).toAddEquiv.toIntLinearEquiv)
  have key : ((StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.mu (SP p) (B := Additive H)).comp
      (tens (SP p) φ)).toAddMonoidHom.comp Θ.symm.toLinearMap.toAddMonoidHom = ψ.toAddMonoidHom := by
    refine ext_of_isLocal p hB _ _ fun a => ?_
    change StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.mu (SP p) (tens (SP p) φ (Θ.symm (a ⊗ₜ 1))) = ψ (a ⊗ₜ 1)
    have : Θ.symm (a ⊗ₜ 1) = (1 : LocalizationCalculus.R (SP p)) ⊗ₜ a := by
      apply Θ.injective
      rw [LinearEquiv.apply_symm_apply]
      change _ = (LinearEquiv.lTensor (Additive G) (eP p).toAddEquiv.toIntLinearEquiv)
        ((TensorProduct.comm ℤ _ _) ((1 : LocalizationCalculus.R (SP p)) ⊗ₜ a))
      rw [TensorProduct.comm_tmul, LinearEquiv.lTensor_tmul]
      congr 1
      exact (map_one (eP p)).symm
    rw [this, hψ]
    simp [StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.mu]
  have hcomp : Function.Bijective ((StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.mu (SP p) (B := Additive H)) ∘
      (tens (SP p) φ)) := by
    have h2 : (⇑(StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.mu (SP p) (B := Additive H)) ∘ ⇑(tens (SP p) φ)) =
        ψ ∘ Θ := by
      funext x
      have := DFunLike.congr_fun key (Θ x)
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, AddEquiv.coe_toAddMonoidHom] at this
      exact this
    rw [h2]; exact ψ.bijective.comp Θ.bijective
  exact (Function.Bijective.of_comp_iff' (StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.bijective_mu (SP p)) _).1 hcomp

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
