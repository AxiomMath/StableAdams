module

public import StableAdams.Geometry.ComplexAnalytic.Unibranch.IdempotentOfGermRing
import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermSquarefree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The germ-ring inputs from UFD and flatness of the germ ring

`germRingInputs_of_ufd_flat`: the squarefree input (δ) of `GermRingInputs` follows from (α) UFD
and (β) flatness (`squarefree_polyAt_of_ufd_flat`).
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

open AnalyticLocal

/-- **(δ) follows from (α) and (β).** -/
theorem germRingInputs_of_ufd_flat
    (hufd : ∀ (n : ℕ) (y₀ : Fin n → ℂ), UniqueFactorizationMonoid (anGermAt y₀))
    (hflat : ∀ (n : ℕ) (y₀ : Fin n → ℂ),
      letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
      Module.Flat (MvPolynomial (Fin n) ℂ) (anGermAt y₀)) : GermRingInputs :=
  ⟨hufd, hflat, fun n y₀ _ hf =>
    @squarefree_polyAt_of_ufd_flat n y₀ (hufd n y₀) (hflat n y₀) _ hf⟩

end AnalyticNormal

end StableAdams.EtaleHomotopyType
