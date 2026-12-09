module


import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.SphereMappingCone
public import StableAdams.AlgebraicTopology.KTheory.Wedge.ExternalProduct
public import TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.Cofibration.Wedge.CircleSphereTwo
import StableAdams.Topology.Homotopy.Cofibration.Wedge.SpherePoint
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-axis HEP for a higher Bott sphere and the literal Bott two-sphere

The controlled deformation at an arbitrary point of a positive-dimensional
Euclidean sphere pairs with the checked Bott north-pole deformation. Generic
two-axis cylinder retraction then proves HEP for their actual fat wedge.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPowerGeometry

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConePoleHEP
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleBottSmash

/-- Any chosen point of a positive-dimensional literal sphere and the Bott
north pole form a cofibrant two-axis fat wedge. -/
theorem sphereBottFatWedge_hep (d : ℕ) (hd : 0 < d)
    (a : Sphere d) :
    TauCeti.HasHomotopyExtensionProperty
      (FatWedge.Space a bottNorth) := by
  cases d with
  | zero => omega
  | succ q =>
      exact fatWedge_hasHomotopyExtensionProperty_of_controlledPoints
        (sphereControlledPoint q a) bottNorthControlledPoint

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPowerGeometry
