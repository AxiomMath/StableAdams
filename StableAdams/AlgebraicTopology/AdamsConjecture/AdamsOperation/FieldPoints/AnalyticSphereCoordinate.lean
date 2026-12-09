module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticPowerMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic Adams operation on the sphere coordinates

For a point `y` of the analytic nerve space `topDiag (anAct J S)` and a support coordinate `j`, the sphere coordinate
`(oisPtHomeo y).1 j ∈ X_{J(t_j)}(ℂ)^{an}`:

* **`psiAnTop_xcoord`**: in the analytic-to-model coordinates `pX`, the sphere coordinate of
  `psiAnTop k J S y` is the model power map `mLabU (·)^k` of that of `y` (`psiAnTop_coord`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (k : ℕ) (hk : 0 < k)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The sphere coordinates of the analytic Adams operation in model coordinates.** -/
theorem psiAnTop_xcoord (s : SimplexCategoryᵒᵖ) (y : (topDiag (anAct J S)).obj s) (j : Fin S.card) :
    pX _ s ((oisPtHomeo J S s (((psiAnTop k hk J S).app s) y).1).1 j) =
      mLabU (powMonoidHom k) _ s (pX _ s ((oisPtHomeo J S s y.1).1 j)) :=
  congrArg (fun z => z.1.1 j)
    (congrFun (congrArg (fun f => (f.app s : _ → _)) (psiAnTop_coord k hk J S)) y)

end StableAdams.ArithmeticFractureSquare.PointNerve
