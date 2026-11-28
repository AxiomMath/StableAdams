module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.NilpotentReduction
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual analytic points of an affine complex scheme

For `Z : Over SpecC` affine with `S = Γ(Z, ⊤)` (a `ℂ`-algebra by `affCoef`):

* `ZAlg Z`: `S` as a `ℂ`-algebra; **`ptAffHomeo Z : ptFunctor.obj Z ≃ₜ AffPt (ZAlg Z)`**, the actual analytic points of
  `Z` are the complex points of `S` (`affModelIso` through `ptFunctor`, then `affPtHomeomorph`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- The global sections of an affine `Z` over `ℂ`, as a `ℂ`-algebra. -/
def ZAlg (Z : Over SpecC) : Type := Γ(Z.left, ⊤)

instance (Z : Over SpecC) : CommRing (ZAlg Z) := inferInstanceAs (CommRing Γ(Z.left, ⊤))

instance (Z : Over SpecC) [IsAffine Z.left] : Algebra ℂ (ZAlg Z) := (affCoef Z).hom.toAlgebra

instance (Z : Over SpecC) [IsReduced Z.left] : IsReduced (ZAlg Z) :=
  inferInstanceAs (IsReduced Γ(Z.left, ⊤))

/-- **The actual analytic points of an affine `Z` are the complex points of its ring of functions.** -/
def ptAffHomeo (Z : Over SpecC) [IsAffine Z.left] : ptFunctor.obj Z ≃ₜ AffPt (ZAlg Z) :=
  (TopCat.homeoOfIso (ptFunctor.mapIso (affModelIso Z))).trans (affPtHomeomorph (ZAlg Z)).symm

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
