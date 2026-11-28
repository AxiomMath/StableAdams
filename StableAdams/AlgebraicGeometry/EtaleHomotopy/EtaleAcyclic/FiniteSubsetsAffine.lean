module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.ArtinSplitting
import StableAdams.RingTheory.Henselian.Join.TensorProduct.LocalFactor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Applying the local joins theorem

The theorem `_root_.supplied_local_joins : StableAdams.EtaleHomotopyType.HS64Local.{u}`
discharges the algebraic hypothesis `HS64Local` of the following results:

* `artinCechSplitting_of_finiteAffine`: `ArtinCechSplitting X` for every quasi-compact `X` in
  which every finite subset lies in an affine open;
* `truncCechRefine_of_finiteAffine`: `TruncCechRefine Ω X n` for every `n` (locally noetherian).

Both are about single schemes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable {X : Scheme.{u}} [CompactSpace X]
  (hX : ∀ s : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U)

include hX

/-- **The displayed Artin splitting for affine-finite schemes**, unconditionally. -/
theorem artinCechSplitting_of_finiteAffine : ArtinCechSplitting X :=
  artinCechSplitting_of_finiteAffine_of_HS64Local supplied_local_joins hX

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsLocallyNoetherian X]
  (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))

include hΩ₀

/-- **Truncated Čech refinement in every degree** for affine-finite locally noetherian `X`. -/
theorem truncCechRefine_of_finiteAffine (n : ℕ) : TruncCechRefine Ω X n :=
  truncCechRefine_of_artinCechSplitting hΩ₀ (artinCechSplitting_of_finiteAffine hX) n

end StableAdams.EtaleHomotopyType
