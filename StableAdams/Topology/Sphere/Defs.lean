module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Category.Init

@[expose] public section

namespace StableAdams.SphereKTheory.EuclideanUnitSphere

/-- The exact unit sphere occurring in the frozen benchmark. -/
noncomputable abbrev Sphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

end StableAdams.SphereKTheory.EuclideanUnitSphere
