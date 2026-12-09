module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.ZigzagGroupInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMapActionNerve

@[expose] public section

/-!
# The state of the represented fixed-index action

For the represented fixed-index action `K_I ↷ O_I` over any base `B`, a test object `T` and a
simplicial degree `s`, `stateOf P s I o a` is the state `o · a` of a `T`-point `o` of `O_I` under a
`T`-point `a` of `K_I`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat MonObj

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay

variable {n : ℕ} {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B}
  {I : Fin n → ℕ}

variable (P s I) in
/-- The state `o · a` of the represented action. -/
def stateOf (o : T ⟶ P.OI I s) (a : T ⟶ P.KI I) : T ⟶ P.OI I s := lift o a ≫ P.actMap I s Finset.univ

variable {m : ℕ} {J : Fin m → ℕ} (d : PtMap m n)

end StableAdams.ConnectiveComplexKTheory.AlgebraMay
