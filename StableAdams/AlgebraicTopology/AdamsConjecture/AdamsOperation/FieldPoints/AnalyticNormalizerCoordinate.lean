module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticPowerMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic Adams operation on the normalizer coordinates

For the continuous `psiAnTop k J S`:

* **`psiAnTop_hcoord`**: on the comparison-group coordinate `H_J(ℂ)` of a point of `O_{J,S}`, `psiAnTop` is
  `normalizerMap (·)^k` in every factor (`pH` coordinates);
* **`psiAnTop_kcoord`**: on the group labels `K_J(ℂ)` of the nerve, it is the model `kLabU (·)^k` (`pK`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (k : ℕ) (hk : 0 < k) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The comparison-group coordinate of the analytic Adams operation.** -/
theorem psiAnTop_hcoord (s : SimplexCategoryᵒᵖ) (y : (topDiag (anAct J S)).obj s) :
    pH J (StableAdams.ArithmeticFractureSquare.PointNerve.oisPtHomeo J S s (((psiAnTop k hk J S).app s) y).1).2 =
      fun t => normalizerMap (powMonoidHom k) (pH J (StableAdams.ArithmeticFractureSquare.PointNerve.oisPtHomeo J S s y.1).2 t) :=
  congrArg (fun z => z.1.2) (congrFun (congrArg (fun f => (f.app s : _ → _)) (psiAnTop_coord k hk J S)) y)

/-- **The group labels of the analytic Adams operation.** -/
theorem psiAnTop_kcoord (s : SimplexCategoryᵒᵖ) (y : (topDiag (anAct J S)).obj s) (i : Fin s.unop.len) :
    pK J ((((psiAnTop k hk J S).app s) y).2 i) = kLabU (powMonoidHom k) J (pK J (y.2 i)) :=
  congrArg (fun z => z.2 i) (congrFun (congrArg (fun f => (f.app s : _ → _)) (psiAnTop_coord k hk J S)) y)

end StableAdams.ArithmeticFractureSquare.PointNerve
