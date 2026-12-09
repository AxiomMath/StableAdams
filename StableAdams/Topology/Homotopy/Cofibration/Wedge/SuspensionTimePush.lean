module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Time coordinates for a strong fat-wedge neighborhood deformation

The coordinate `u` measures distance in suspension time from the upper pole.
The simultaneous push `u ↦ max 0 (u - 2v(1-u))` fixes either axis,
preserves both suspension endpoints, and kills the smaller coordinate when it
is at most one half. The corresponding time maps descend through suspension
quotients in the next module.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR

/-- Reflection of the unit interval, used to turn suspension time into
upper-pole distance. -/
def flip (t : unitInterval) : unitInterval :=
  ⟨1 - (t : ℝ), ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩

@[simp] theorem flip_zero : flip 0 = 1 := by
  apply Subtype.ext
  norm_num [flip]

@[simp] theorem flip_one : flip 1 = 0 := by
  apply Subtype.ext
  norm_num [flip]

@[simp] theorem flip_flip (t : unitInterval) : flip (flip t) = t := by
  apply Subtype.ext
  simp [flip]

theorem continuous_flip : Continuous flip := by
  apply Continuous.subtype_mk
  change Continuous (fun t : unitInterval => (1 : ℝ) - (t : ℝ))
  fun_prop

/-- Push the first upper-pole distance toward zero using the second one.
The factor `1-u` fixes the opposite suspension pole. -/
def pushRadius (u v : unitInterval) : unitInterval := by
  refine ⟨max 0 ((u : ℝ) - 2 * (v : ℝ) * (1 - (u : ℝ))), ?_⟩
  constructor
  · exact le_max_left _ _
  · apply max_le
    · norm_num
    · have h : 0 ≤ 2 * (v : ℝ) * (1 - (u : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) v.property.1)
          (sub_nonneg.mpr u.property.2)
      exact (sub_le_self _ h).trans u.property.2

theorem continuous_pushRadius :
    Continuous (fun p : unitInterval × unitInterval => pushRadius p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × unitInterval =>
    max (0 : ℝ) ((p.1 : ℝ) - 2 * (p.2 : ℝ) * (1 - (p.1 : ℝ))))
  fun_prop

@[simp] theorem pushRadius_zero (v : unitInterval) : pushRadius 0 v = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (0 - 2 * (v : ℝ) * (1 - 0)) = 0
  exact max_eq_left (by nlinarith [v.property.1])

@[simp] theorem pushRadius_one (v : unitInterval) : pushRadius 1 v = 1 := by
  apply Subtype.ext
  norm_num [pushRadius]

@[simp] theorem pushRadius_other_zero (u : unitInterval) : pushRadius u 0 = u := by
  apply Subtype.ext
  change max (0 : ℝ) ((u : ℝ) - 2 * 0 * (1 - (u : ℝ))) = (u : ℝ)
  simpa using max_eq_right u.property.1

/-- If the first radius is the smaller one and at most one half, the endpoint
push sends it exactly to the upper pole. -/
theorem pushRadius_eq_zero_of_le (u v : unitInterval)
    (huv : (u : ℝ) ≤ (v : ℝ)) (hu : (u : ℝ) ≤ 1 / 2) :
    pushRadius u v = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) ((u : ℝ) - 2 * (v : ℝ) * (1 - (u : ℝ))) = 0
  apply max_eq_left
  have hnonneg : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr u.property.2
  have hmul : (u : ℝ) * (1 - (u : ℝ)) ≤
      (v : ℝ) * (1 - (u : ℝ)) :=
    mul_le_mul_of_nonneg_right huv hnonneg
  have hhalf : 0 ≤ 1 - 2 * (u : ℝ) := by linarith
  have hself : (u : ℝ) ≤ 2 * (u : ℝ) * (1 - (u : ℝ)) := by
    nlinarith [mul_nonneg u.property.1 hhalf]
  nlinarith

/-- Interpolate from the original radius to its pushed value. -/
def interpolateRadius (s u v : unitInterval) : unitInterval := by
  refine ⟨(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (pushRadius u v : ℝ), ?_⟩
  exact (convex_Icc (0 : ℝ) 1) u.property (pushRadius u v).property
    (sub_nonneg.mpr s.property.2) s.property.1 (by ring)

theorem continuous_interpolateRadius :
    Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      interpolateRadius p.1.1 p.1.2 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
    (1 - (p.1.1 : ℝ)) * (p.1.2 : ℝ) +
      (p.1.1 : ℝ) * (pushRadius p.1.2 p.2 : ℝ))
  have hpush : Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      (pushRadius p.1.2 p.2 : ℝ)) :=
    continuous_subtype_val.comp
      (continuous_pushRadius.comp (continuous_fst.snd.prodMk continuous_snd))
  fun_prop (disch := assumption)

@[simp] theorem interpolateRadius_one (u v : unitInterval) :
    interpolateRadius 1 u v = pushRadius u v := by
  apply Subtype.ext
  simp [interpolateRadius]

@[simp] theorem interpolateRadius_first_zero (s v : unitInterval) :
    interpolateRadius s 0 v = 0 := by
  apply Subtype.ext
  simp [interpolateRadius]

@[simp] theorem interpolateRadius_first_one (s v : unitInterval) :
    interpolateRadius s 1 v = 1 := by
  apply Subtype.ext
  simp [interpolateRadius]

@[simp] theorem interpolateRadius_other_zero (s u : unitInterval) :
    interpolateRadius s u 0 = u := by
  apply Subtype.ext
  simp [interpolateRadius]
  ring

/-- Interpolate the corresponding suspension time. -/
def pushTime (s t v : unitInterval) : unitInterval :=
  flip (interpolateRadius s (flip t) v)

theorem continuous_pushTime :
    Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      pushTime p.1.1 p.2 p.1.2) := by
  have hmap : Continuous (fun p : (unitInterval × unitInterval) × unitInterval =>
      ((p.1.1, flip p.2), p.1.2)) :=
    (continuous_fst.fst.prodMk (continuous_flip.comp continuous_snd)).prodMk
      continuous_fst.snd
  exact continuous_flip.comp (continuous_interpolateRadius.comp hmap)

@[simp] theorem pushTime_one (t v : unitInterval) :
    pushTime 1 t v = flip (pushRadius (flip t) v) := by
  simp [pushTime]

@[simp] theorem pushTime_endpoint_zero (s v : unitInterval) :
    pushTime s 0 v = 0 := by
  simp [pushTime]

@[simp] theorem pushTime_endpoint_one (s v : unitInterval) :
    pushTime s 1 v = 1 := by
  simp [pushTime]

@[simp] theorem pushTime_other_zero (s t : unitInterval) :
    pushTime s t 0 = t := by
  simp [pushTime]

theorem pushTime_one_of_radius_small (t v : unitInterval)
    (htv : (flip t : ℝ) ≤ (v : ℝ)) (ht : (flip t : ℝ) ≤ 1 / 2) :
    pushTime 1 t v = 1 := by
  rw [pushTime_one, pushRadius_eq_zero_of_le (flip t) v htv ht]
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottFatWedgeNDR
