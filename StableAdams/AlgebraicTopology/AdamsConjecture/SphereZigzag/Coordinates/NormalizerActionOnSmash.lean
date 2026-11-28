module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `(E, N)` coordinate as a smash

* `xrE`: `enBlock.Xr (m + 1) ≃ₜ ⋀_{j ≤ m} M(ℂ ∖ 0 ↪ ℂ)` (`toMSmash`), with `xrE_mkR`.
-/

noncomputable section

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.SectionedFibrationClassification StableAdams.SimplicialSpaceRealization
  StableAdams.ArithmeticFractureSquare.CompactTest Topology

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable (m : ℕ)

/-- `enBlock.Xr (m + 1) ≃ₜ ⋀_{j ≤ m} M(ℂ ∖ 0 ↪ ℂ)`. -/
def xrE : enBlock.Xr (m + 1) ≃ₜ MSmash (eFam m) := enBlock.toMSmash (m + 1)

theorem xrE_mkR (s : SimplexCategory) (y : GradedPermCat.XP PEN (m + 1) (op s)) (τ : Δ.{0} s) :
    xrE m (enBlock.mkR s y τ) = fwdS (eFam m) s (EConeHomeo m s y, τ) := rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
