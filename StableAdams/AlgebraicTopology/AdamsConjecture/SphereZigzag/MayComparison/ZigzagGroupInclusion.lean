module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The group map of the zigzag leg `E → D`

`sphereTauHom_fG_succ`: in positive rank the group map of `sphereTauHom B` is the inclusion
`monoInc : N_n → GL_n`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay

universe v u

section Zigzag

variable (B : Scheme.{0})

/-- The group map of `E → D` in positive rank is the inclusion `N_n → GL_n`. -/
theorem sphereTauHom_fG_succ (k : ℕ) : (sphereTauHom B).fG (k + 1) = monoInc := rfl

end Zigzag

end StableAdams.ConnectiveComplexKTheory.AlgebraMay
