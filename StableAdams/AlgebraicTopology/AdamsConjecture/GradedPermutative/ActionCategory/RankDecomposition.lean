module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Basic
public import StableAdams.AlgebraicGeometry.Limits.MapIntoSigma
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of the all-rank internal action category
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (s : SimplexCategoryᵒᵖ) {T : Scheme.{0}}

lemma rankPiece_srcT (m : T ⟶ P.TM s) (n : ℕ) : rankPiece (m ≫ P.srcT s) n = rankPiece m n :=
  rankPiece_comp_map _ m n

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
