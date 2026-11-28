module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.PowerLoopAdditivity
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.BottLineClutching
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual Bott line is the positive scalar-loop generator on S²

The canonical unstabilized Bott frames identify the chosen projection-cycle
class with the explicit positive first-power loop projector. The checked
additive law then computes every scalar-power projector class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Every actual transition-power projector on the literal metric two-sphere
represents its integer multiple of the chosen reduced Bott projection. -/
theorem transitionPowerClass_eq_zsmul_bott (k : ℤ) :
    transitionPowerClass k = k • bottReducedKZero bottNorth := by
  rw [transitionPowerClass_eq_zsmul, ← bottReducedKZero_eq_transitionPowerClass_one]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
