module

public import StableAdams.Topology.Homotopy.Cofibration.Wedge.SphereTwoSuspension
public import StableAdams.Topology.Homotopy.Cofibration.Wedge.SuspensionPole

import all TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# The literal S¹ × S² fat-wedge quotient

The chosen circle point and the genuine Bott north pole are upper suspension
poles under explicit homeomorphisms. Their controlled point deformations give
HEP for the actual fat wedge. Stereographic charts identify its open
complement with ℝ × ℝ², so its one-point compactification is the benchmark's
literal Euclidean S³. This file computes geometry, not a K₀ group.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleBottSmash

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConePoleHEP

private instance : Nonempty (Sphere 0) := ⟨spherePoint 0⟩

/-- The actual Bott north pole has an explicit controlled deformation. -/
def bottNorthControlledPoint :
    ControlledPointDeformation SphereTwo bottNorth := by
  simpa only [pointedSphereTwoHomeomorph_upperPole] using
    (upperPoleControlledPoint (X := CircleOne)).mapHomeomorph
      pointedSphereTwoHomeomorph

abbrev PlaneOne := EuclideanSpace ℝ (Fin 1)
abbrev PlaneTwo := EuclideanSpace ℝ (Fin 2)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleBottSmash
