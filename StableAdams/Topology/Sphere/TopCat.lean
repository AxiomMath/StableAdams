module

import all TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section

/-!
# Integral singular cohomology of the exact Euclidean sphere model

This file fixes the coefficient object and relates the benchmark's raw metric
sphere to `TopCat.sphere`.  The latter wraps the same sphere in `ULift`.
No additive cohomology computation is assumed by these definitions.
-/

noncomputable section

open CategoryTheory Limits

namespace StableAdams.SphereKTheory.SphereCohomology

/-- The precise sphere subtype in the benchmark statement. -/
abbrev Sphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The precise sphere subtype, viewed in `TopCat`. -/
abbrev sphereCat (d : ℕ) : TopCat.{0} := TopCat.of (Sphere d)

end StableAdams.SphereKTheory.SphereCohomology
