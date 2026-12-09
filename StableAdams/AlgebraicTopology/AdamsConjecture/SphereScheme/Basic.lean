module

public import StableAdams.AlgebraicGeometry.AffineSpace.CoordinateProduct
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The explicit sphere schemes `D^n`, `S^n`, `E^n`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable (B : Scheme.{0})

/-- `D^n = C(U_n ↪ A_n)` as a split pointed simplicial `B`-scheme. -/
noncomputable def sphereSplitD (n : ℕ) : SplitSimplicial B :=
  coneSplit ((puncturedOpens B n).ι ≫ AffA B n ↘ B) (AffA B n ↘ B) (puncturedOpens B n).ι rfl

/-- `S = C(U_1 → B)` as a split pointed simplicial `B`-scheme. -/
noncomputable def sphereSplitS : SplitSimplicial B :=
  coneSplit ((puncturedOpens B 1).ι ≫ AffA B 1 ↘ B) (𝟙 B)
    ((puncturedOpens B 1).ι ≫ AffA B 1 ↘ B) (Category.comp_id _)

lemma sphereSplitD_toSimplicial (n : ℕ) : (sphereSplitD B n).toSimplicial = sphereD B n := rfl

lemma sphereSplitS_toSimplicial : (sphereSplitS B).toSimplicial = sphereS B := rfl

end StableAdams.AlgebraicPermutativeCategories
