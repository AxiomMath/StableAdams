module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.BasepointFixed
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.LocallyCompactHausdorff
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.RigidRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unconditional pointed labels for the realized sphere models

`SphereScheme/PermutativeModel/BasepointFixed.lean` proves `BasepointFixed` for the three sphere
systems over any base. At `SpecC`, through `pointedLabels_of_basepointFixed`, labels fix the
realized basepoints of `(E, N)` and `(D, GL)`, unconditionally (`realizedEN_pointedLabels`,
`realizedDGL_pointedLabels`).
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres
 StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed

/-- **Labels fix the realized basepoints** in `(E, N)`. -/
theorem realizedEN_pointedLabels : PointedLabels realizedEN :=
  pointedLabels_of_basepointFixed enBlock enGroupConds (basepointFixed_EN SpecC)

/-- **Labels fix the realized basepoints** in `(D, GL)`. -/
theorem realizedDGL_pointedLabels : PointedLabels realizedDGL :=
  pointedLabels_of_basepointFixed dglBlock dglGroupConds (basepointFixed_DGL SpecC)

variable (n : ℕ) (I : JJ n → ℕ) {S : RigidSubset (Fin (n + 1)) 0} (R : RigidSubset (Fin (n + 1)) 0)

variable (S : RigidSubset (Fin (n + 1)) 0)

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
