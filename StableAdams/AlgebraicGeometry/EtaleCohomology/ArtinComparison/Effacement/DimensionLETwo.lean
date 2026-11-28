module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.NilpotentReduction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced coordinate ring of an affine complex scheme

For an affine `Z` over `Spec ℂ`, `ZRed Z = Γ(Z, ⊤) ⧸ nil` is the reduced coordinate ring, with its
`ℂ`-algebra structure from the affine model (`affCoef`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- The reduced coordinate ring of an affine `Z`. -/
abbrev ZRed (Z : Over SpecC) : Type := Γ(Z.left, ⊤) ⧸ nilradical Γ(Z.left, ⊤)

instance (Z : Over SpecC) [IsAffine Z.left] : Algebra ℂ (ZRed Z) :=
  ((affCoef Z ≫ mkN Γ(Z.left, ⊤)).hom).toAlgebra

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
