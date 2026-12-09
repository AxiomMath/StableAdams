module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeZero
import StableAdams.AlgebraicGeometry.Analytification.Connected.IrreducibleAffine
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic path components of complex schemes locally of finite type

A restatement of
`StableAdams.AlgebraicPermutativeCategories.AffineCore.analyticPathComponents_lft`
for `Artin.AnalyticPathComponents`, which has the same body as
`StableAdams.AlgebraicPermutativeCategories.AnalyticPathComponents`.

* `analyticPathComponents_lft`: `AnalyticPathComponents Y` for every `Y` locally of finite type over
  `Spec ℂ` (`Scheme.{0}`, actual evaluation/chart topology);
* `analyticPi0Coh_lft`: hence `AnalyticPi0Coh k Y` (`analyticPi0Coh_of_pathComponents`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.Artin

theorem analyticPathComponents_lft (Y : Over StableAdams.AlgebraicPermutativeCategories.SpecC)
    [LocallyOfFiniteType Y.hom] : AnalyticPathComponents Y :=
  StableAdams.AlgebraicPermutativeCategories.AffineCore.analyticPathComponents_lft Y

theorem analyticPi0Coh_lft (k : Type) [Field k] (Y : Over StableAdams.AlgebraicPermutativeCategories.SpecC)
    [LocallyOfFiniteType Y.hom] : AnalyticPi0Coh k Y :=
  analyticPi0Coh_of_pathComponents k Y (analyticPathComponents_lft Y)

end StableAdams.EtaleHomotopyType.Artin
