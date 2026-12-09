module

public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cells of a parameterized cube attachment

For a family of parameter spaces `B_i` (`i : ι`) and dimensions `d_i`, `Cells d B` is the
disjoint union `Σ i, B_i × I^{d_i}` of the cells and `BdryCells d B` the disjoint union
`Σ i, B_i × ∂I^{d_i}` of their boundaries.
-/

open CategoryTheory Limits Topology Set unitInterval

universe u v

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.CubeAttachment

open StableAdams.ArithmeticFractureSquare.Serre

/-! ### The cells -/

section Cells

variable {ι : Type u} (d : ι → ℕ) (B : ι → TopCat.{u})

/-- The cells `Σ i, B_i × I^{d_i}`. -/
abbrev Cells : Type u := Σ i, B i × Cube (d i)

/-- `Σ i, B_i × ∂I^{d_i}` as a disjoint union. -/
abbrev BdryCells : Type u := Σ i, B i × cubeBoundary (d i)

variable {B} {A : TopCat.{u}} (φ : ∀ i, C(B i × cubeBoundary (d i), A))

end Cells

end StableAdams.ArithmeticFractureSquare.CubeAttachment
