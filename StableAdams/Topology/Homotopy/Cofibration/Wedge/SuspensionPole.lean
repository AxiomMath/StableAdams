module

public import StableAdams.Topology.Homotopy.Cofibration.Wedge.ControlledPoint
public import StableAdams.Topology.Homotopy.Cofibration.Wedge.SuspensionDeformation
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
A controlled point deformation of either suspension pole.  The radius is
`min 1 (2 * distance-to-pole)`, while the spatial deformation uses the
already checked continuous suspension time push.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConePoleHEP

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR
open StableAdams.SphereKTheory.TopologicalMappingCone

/-- Transport controlled point data through a homeomorphism. -/
def ControlledPointDeformation.mapHomeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a : X}
    (D : ControlledPointDeformation X a) (e : X ≃ₜ Y) :
    ControlledPointDeformation Y (e a) where
  radius := ⟨fun y => D.radius (e.symm y),
    D.radius.continuous.comp e.symm.continuous⟩
  deform := ⟨fun p => e (D.deform (p.1, e.symm p.2)),
    e.continuous.comp (D.deform.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  radius_point := by
    change D.radius (e.symm (e a)) = 0
    rw [e.symm_apply_apply, D.radius_point]
  deform_zero := by
    intro y
    change e (D.deform (0, e.symm y)) = y
    rw [D.deform_zero, e.apply_symm_apply]
  deform_point := by
    intro t
    change e (D.deform (t, e.symm (e a))) = e a
    rw [e.symm_apply_apply, D.deform_point]
  deform_to_point := by
    intro y t hr ht
    change e (D.deform (t, e.symm y)) = e a
    rw [D.deform_to_point (e.symm y) t hr ht]

/-- The lower-collar radius dominates the original interval coordinate. -/
theorem le_collarRadius (u : unitInterval) : u ≤ collarRadius u := by
  change (u : ℝ) ≤ min 1 (2 * (u : ℝ))
  apply le_min
  · exact u.property.2
  · linarith [u.property.1]

variable {X : Type} [TopologicalSpace X] [Nonempty X]

/-- A controlled deformation of the upper suspension pole. -/
def upperPoleControlledPoint :
    ControlledPointDeformation (Suspension X) (upperPole X) where
  radius := ⟨fun z => collarRadius (radius z),
    continuous_collarRadius.comp continuous_radius⟩
  deform := ⟨fun p => timeDeform ((1, p.1), p.2),
    continuous_timeDeform.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
  radius_point := by
    change collarRadius (radius (upperPole X)) = 0
    rw [radius_upperPole, collarRadius_zero]
  deform_zero := by
    intro z
    exact timeDeform_other_zero 1 z
  deform_point := by
    intro t
    exact timeDeform_upperPole 1 t
  deform_to_point := by
    intro z t hr ht
    change timeDeform ((1, t), z) = upperPole X
    apply timeDeform_one_eq_upperPole t z
    · exact le_of_lt ((collarRadius_lt_one_iff (radius z)).mp hr)
    · exact (le_collarRadius (radius z)).trans ht

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConePoleHEP
