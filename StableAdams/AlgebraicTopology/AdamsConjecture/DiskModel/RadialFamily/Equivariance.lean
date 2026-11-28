module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.SmashHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cone map `coneLin` preserves the radial coordinate

`rad_coneLin`: for a continuous linear automorphism `g` of `V n`, the cone map `coneLin g` of the
mapping cone `MCone (iota n)` preserves the radial coordinate `rad`.
-/

open Topology Filter unitInterval CompactCoherentification StableAdams.AlgebraicPermutativeCategories StableAdams.SimplicialSpaceRealization

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ}

/-- **`coneLin` preserves the radial coordinate.** -/
theorem rad_coneLin (g : (V n) ≃L[ℂ] (V n)) (x : MCone (iota n)) : rad (coneLin g x) = rad x := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  rcases y with _ | a | ⟨u, τ⟩ <;> rfl

end StableAdams.ArithmeticFractureSquare.Coherent
