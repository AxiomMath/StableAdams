module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-- `𝕊^0` is the prescribed point. -/
instance uniqueSphT0 : Unique (SphT 0) := inferInstanceAs (Unique PUnit.{1})

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
