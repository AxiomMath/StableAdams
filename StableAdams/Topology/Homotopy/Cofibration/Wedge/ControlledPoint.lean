module

public import StableAdams.Topology.Homotopy.MappingCone.BaseCofibration
public import StableAdams.AlgebraicTopology.KTheory.Wedge.ExternalProduct

import all TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
A controlled deformation of each point gives an explicit cylinder retraction
for the union of the two coordinate axes in a product. The remaining cone
geometry is to construct this controlled datum for its two literal poles.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConePoleHEP

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.TopologicalMappingCone

/-- A point deformation whose time to reach the point is bounded by a
continuous radius. Radius one imposes no contraction requirement. -/
structure ControlledPointDeformation (X : Type) [TopologicalSpace X] (a : X) where
  radius : C(X, unitInterval)
  deform : C(unitInterval × X, X)
  radius_point : radius a = 0
  deform_zero : ∀ x : X, deform (0, x) = x
  deform_point : ∀ t : unitInterval, deform (t, a) = a
  deform_to_point : ∀ (x : X) (t : unitInterval),
    (radius x : ℝ) < 1 → radius x ≤ t → deform (t, x) = a

/-- Minimum of two interval coordinates, as a continuous interval map. -/
def intervalMin (t u : unitInterval) : unitInterval :=
  ⟨min (t : ℝ) (u : ℝ),
    ⟨le_min t.property.1 u.property.1,
      (min_le_left _ _).trans t.property.2⟩⟩

theorem continuous_intervalMin :
    Continuous (fun p : unitInterval × unitInterval => intervalMin p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × unitInterval => min (p.1 : ℝ) (p.2 : ℝ))
  exact (continuous_subtype_val.comp continuous_fst).min
    (continuous_subtype_val.comp continuous_snd)

@[simp] theorem intervalMin_zero_left (u : unitInterval) : intervalMin 0 u = 0 := by
  apply Subtype.ext
  change min (0 : ℝ) (u : ℝ) = 0
  exact min_eq_left u.property.1

@[simp] theorem intervalMin_zero_right (t : unitInterval) : intervalMin t 0 = 0 := by
  apply Subtype.ext
  change min (t : ℝ) (0 : ℝ) = 0
  exact min_eq_right t.property.1

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {a : X} {b : Y}

/-- Simultaneously deform both factors, limiting each factor's deformation
time by the radius of the other factor. -/
def controlledProductDeform
    (DA : ControlledPointDeformation X a)
    (DB : ControlledPointDeformation Y b) :
    C(unitInterval × (X × Y), X × Y) := by
  refine ⟨fun p =>
    (DA.deform (intervalMin p.1 (DB.radius p.2.2), p.2.1),
     DB.deform (intervalMin p.1 (DA.radius p.2.1), p.2.2)), ?_⟩
  have htimeA : Continuous (fun p : unitInterval × (X × Y) =>
      intervalMin p.1 (DB.radius p.2.2)) :=
    continuous_intervalMin.comp
      (continuous_fst.prodMk (DB.radius.continuous.comp continuous_snd.snd))
  have htimeB : Continuous (fun p : unitInterval × (X × Y) =>
      intervalMin p.1 (DA.radius p.2.1)) :=
    continuous_intervalMin.comp
      (continuous_fst.prodMk (DA.radius.continuous.comp continuous_snd.fst))
  exact (DA.deform.continuous.comp (htimeA.prodMk continuous_snd.fst)).prodMk
    (DB.deform.continuous.comp (htimeB.prodMk continuous_snd.snd))

/-- The minimum point radius of the two factors. -/
def controlledWedgeRadius
    (DA : ControlledPointDeformation X a)
    (DB : ControlledPointDeformation Y b) :
    C(X × Y, unitInterval) :=
  ⟨fun p => intervalMin (DA.radius p.1) (DB.radius p.2),
    continuous_intervalMin.comp
      ((DA.radius.continuous.comp continuous_fst).prodMk
        (DB.radius.continuous.comp continuous_snd))⟩

/-- Retract the product cylinder onto time zero plus the two point axes. -/
def controlledWedgeCylinderRetraction
    (DA : ControlledPointDeformation X a)
    (DB : ControlledPointDeformation Y b) :
    C(unitInterval × (X × Y), unitInterval × (X × Y)) :=
  ⟨fun p =>
    (extensionRetractionTime p.1 (controlledWedgeRadius DA DB p.2),
      controlledProductDeform DA DB p), by
    exact (continuous_extensionRetractionTime.comp
      (continuous_fst.prodMk
        ((controlledWedgeRadius DA DB).continuous.comp continuous_snd))).prodMk
      (controlledProductDeform DA DB).continuous⟩

/-- The controlled retraction lands in the fat-wedge extension domain. -/
theorem controlledWedgeCylinderRetraction_mem
    (DA : ControlledPointDeformation X a)
    (DB : ControlledPointDeformation Y b)
    (p : unitInterval × (X × Y)) :
    controlledWedgeCylinderRetraction DA DB p ∈
      TauCeti.cylinderExtensionDomain (FatWedge.Space a b) := by
  let u := DA.radius p.2.1
  let v := DB.radius p.2.2
  by_cases ht : (p.1 : ℝ) ≤ 2 * (intervalMin u v : ℝ)
  · left
    exact extensionRetractionTime_eq_zero_of_le_twice
      p.1 (controlledWedgeRadius DA DB p.2) ht
  · right
    have hstrict : 2 * (intervalMin u v : ℝ) < (p.1 : ℝ) := lt_of_not_ge ht
    rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
    · left
      have hmin : (intervalMin u v : ℝ) = (u : ℝ) := min_eq_left huv
      have hu : (u : ℝ) < 1 := by
        have hp := p.1.property.2
        rw [hmin] at hstrict
        linarith
      have hle : u ≤ intervalMin p.1 v := by
        change (u : ℝ) ≤ min (p.1 : ℝ) (v : ℝ)
        apply le_min
        · rw [hmin] at hstrict
          linarith [u.property.1]
        · exact huv
      exact DA.deform_to_point p.2.1 _ hu hle
    · right
      have hmin : (intervalMin u v : ℝ) = (v : ℝ) := min_eq_right hvu
      have hv : (v : ℝ) < 1 := by
        have hp := p.1.property.2
        rw [hmin] at hstrict
        linarith
      have hle : v ≤ intervalMin p.1 u := by
        change (v : ℝ) ≤ min (p.1 : ℝ) (u : ℝ)
        apply le_min
        · rw [hmin] at hstrict
          linarith [v.property.1]
        · exact hvu
      exact DB.deform_to_point p.2.2 _ hv hle

/-- The controlled retraction fixes the whole extension domain. -/
theorem controlledWedgeCylinderRetraction_fixed
    (DA : ControlledPointDeformation X a)
    (DB : ControlledPointDeformation Y b)
    (p : unitInterval × (X × Y))
    (hp : p ∈ TauCeti.cylinderExtensionDomain (FatWedge.Space a b)) :
    controlledWedgeCylinderRetraction DA DB p = p := by
  rcases p with ⟨t, x, y⟩
  rcases hp with ht | hxy
  · change t = 0 at ht
    subst t
    apply Prod.ext
    · exact extensionRetractionTime_zero_time _
    · apply Prod.ext
      · change DA.deform (intervalMin 0 (DB.radius y), x) = x
        rw [intervalMin_zero_left]
        exact DA.deform_zero x
      · change DB.deform (intervalMin 0 (DA.radius x), y) = y
        rw [intervalMin_zero_left]
        exact DB.deform_zero y
  · rcases hxy with hx | hy
    · change x = a at hx
      subst x
      apply Prod.ext
      · change extensionRetractionTime t (intervalMin (DA.radius a) (DB.radius y)) = t
        rw [DA.radius_point, intervalMin_zero_left, extensionRetractionTime_zero_height]
      · apply Prod.ext
        · change DA.deform (intervalMin t (DB.radius y), a) = a
          exact DA.deform_point _
        · change DB.deform (intervalMin t (DA.radius a), y) = y
          rw [DA.radius_point, intervalMin_zero_right]
          exact DB.deform_zero y
    · change y = b at hy
      subst y
      apply Prod.ext
      · change extensionRetractionTime t (intervalMin (DA.radius x) (DB.radius b)) = t
        rw [DB.radius_point, intervalMin_zero_right, extensionRetractionTime_zero_height]
      · apply Prod.ext
        · change DA.deform (intervalMin t (DB.radius b), x) = x
          rw [DB.radius_point, intervalMin_zero_right]
          exact DA.deform_zero x
        · change DB.deform (intervalMin t (DA.radius x), b) = b
          exact DB.deform_point _

/-- Controlled point deformations imply HEP for their asymmetric fat wedge. -/
theorem fatWedge_hasHomotopyExtensionProperty_of_controlledPoints
    [T2Space X] [T2Space Y]
    (DA : ControlledPointDeformation X a)
    (DB : ControlledPointDeformation Y b) :
    TauCeti.HasHomotopyExtensionProperty (FatWedge.Space a b) := by
  have hclosed : IsClosed (FatWedge.Space a b) := by
    change IsClosed ({p : X × Y | p.1 = a} ∪ {p : X × Y | p.2 = b})
    exact (isClosed_singleton.preimage (continuous_fst :
      Continuous (fun p : X × Y => p.1))).union
      (isClosed_singleton.preimage (continuous_snd :
        Continuous (fun p : X × Y => p.2)))
  exact @TauCeti.hasHomotopyExtensionProperty_of_retraction
    (X × Y) (FatWedge.Space a b) inferInstance hclosed
    (controlledWedgeCylinderRetraction DA DB)
    (controlledWedgeCylinderRetraction_mem DA DB)
    (controlledWedgeCylinderRetraction_fixed DA DB)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConePoleHEP
