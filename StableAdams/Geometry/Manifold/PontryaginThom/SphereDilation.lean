module

public import StableAdams.Geometry.Manifold.PontryaginThom.Generator
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Stereographic dilations of the unit sphere

Scaling stereographic coordinates based at the south pole extends continuously
over that pole.  The formula below is written in horizontal/vertical coordinates,
so it is globally smooth along the unit sphere and easy to vary in a homotopy.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData

/-- The southern plateau does not create any new preimage of the north pole. -/
theorem plateauMap_eq_ptNorthPole_iff (u : UnitSphere E) :
    plateauMap d u = ptNorthPole ↔ u = ptNorthPole := by
  constructor
  · intro hu
    have habs := abs_vertC_le_one (UnitSphere.norm_coe u)
    have hzlower : -1 ≤ vertC (u : E) := neg_le_of_abs_le habs
    have hz : -(1 / 4) ≤ vertC (u : E) := by
      by_contra hz
      have hzlt : vertC (u : E) < -(1 / 4) := lt_of_not_ge hz
      have hone : 0 ≤ 1 + vertC (u : E) := by linarith
      have hB : plateauB (vertC (u : E)) < 0 := by
        unfold plateauB
        calc
          plateauA (vertC (u : E)) * (1 + vertC (u : E)) - 1 ≤
              1 * (1 + vertC (u : E)) - 1 :=
            sub_le_sub_right (mul_le_mul_of_nonneg_right
              (plateauA_le_one _) hone) 1
          _ < 0 := by linarith
      have hinv : 0 < ‖plateauAux (u : E)‖⁻¹ :=
        inv_pos.mpr (norm_pos_iff.mpr
          (plateauAux_ne_zero (UnitSphere.norm_coe u)))
      have hvneg : vertC ((plateauMap d u : UnitSphere E) : E) < 0 := by
        rw [plateauMap_coe]
        change ‖plateauAux (u : E)‖⁻¹ * vertC (plateauAux (u : E)) < 0
        rw [vertC_plateauAux_eq]
        exact mul_neg_of_pos_of_neg hinv hB
      rw [hu, ptNorthPole_coe, vertC_eLast] at hvneg
      norm_num at hvneg
    rwa [plateauMap_of_ge hz] at hu
  · rintro rfl
    apply plateauMap_of_ge
    rw [ptNorthPole_coe, vertC_eLast]
    norm_num

/-! ## The horizontal chart centered at the north pole -/

/-- Stereographic coordinates based at the south pole, divided by the factor
`8` built into `diagonalGeneratorMap`.  It is used only where the denominator
is nonzero (in particular, near the north pole). -/
def northStereoChart (u : E) : D :=
  (4 * (1 + vertC u))⁻¹ • initCLM d u

/-- A globally positive smooth replacement for `1 + vertC u`.  On the
northern cap it is literally `1 + vertC u`, while near and below the south
pole it is bounded away from zero. -/
def globalNorthStereoDenom (u : E) : ℝ :=
  1 + plateauA (vertC u) * vertC u

theorem globalNorthStereoDenom_pos (u : E) :
    0 < globalNorthStereoDenom u := by
  unfold globalNorthStereoDenom
  by_cases hz : vertC u ≤ -(1 / 2)
  · rw [plateauA_of_le hz]
    norm_num
  · by_cases hz' : -(1 / 4) ≤ vertC u
    · rw [plateauA_of_ge hz']
      linarith
    · have hA0 := plateauA_nonneg (vertC u)
      have hA1 := plateauA_le_one (vertC u)
      have hzneg : vertC u < 0 := by linarith
      have hmul : vertC u ≤ plateauA (vertC u) * vertC u := by
        nlinarith
      linarith

/-- A global smooth extension of the north stereographic chart. -/
def globalNorthStereoChart (u : E) : D :=
  (4 * globalNorthStereoDenom u)⁻¹ • initCLM d u

theorem contDiff_globalNorthStereoChart :
    ContDiff ℝ ∞ (globalNorthStereoChart (d := d)) := by
  unfold globalNorthStereoChart
  have hden : ContDiff ℝ ∞ (globalNorthStereoDenom (d := d)) := by
    unfold globalNorthStereoDenom
    exact contDiff_const.add
      ((contDiff_plateauA.comp contDiff_vertC).mul contDiff_vertC)
  exact ((contDiff_const.mul hden).inv fun u => by
    exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (globalNorthStereoDenom_pos u).ne').smul
      (initCLM d).contDiff

theorem globalNorthStereoChart_eq_northStereoChart
    {u : E} (hu : -(1 / 4) ≤ vertC u) :
    globalNorthStereoChart u = northStereoChart u := by
  simp [globalNorthStereoChart, globalNorthStereoDenom, northStereoChart,
    plateauA_of_ge hu]

@[simp] theorem globalNorthStereoChart_eLast :
    globalNorthStereoChart (d := d) (eLast d) = 0 := by
  simp [globalNorthStereoChart, initCLM_eLast]

theorem fderiv_globalNorthStereoChart_eLast :
    fderiv ℝ (globalNorthStereoChart (d := d)) (eLast d) =
      (1 / 8 : ℝ) • initCLM d := by
  let a : E → ℝ := fun u => (4 * globalNorthStereoDenom u)⁻¹
  have ha : DifferentiableAt ℝ a (eLast d) := by
    have hden : ContDiff ℝ ∞ (globalNorthStereoDenom (d := d)) := by
      unfold globalNorthStereoDenom
      exact contDiff_const.add
        ((contDiff_plateauA.comp contDiff_vertC).mul contDiff_vertC)
    have ha' : ContDiff ℝ ∞ a := by
      dsimp only [a]
      exact (contDiff_const.mul hden).inv fun u =>
        mul_ne_zero (by norm_num) (globalNorthStereoDenom_pos u).ne'
    exact ha'.differentiable (by simp) |>.differentiableAt
  have hi : DifferentiableAt ℝ (initCLM d : E → D) (eLast d) :=
    (initCLM d).differentiable.differentiableAt
  change fderiv ℝ (fun u => a u • initCLM d u) (eLast d) = _
  have hae : a (eLast d) = 1 / 8 := by
    simp [a, globalNorthStereoDenom, vertC_eLast,
      plateauA_of_ge (by norm_num : -(1 / 4 : ℝ) ≤ 1)]
    norm_num
  rw [fderiv_fun_smul ha hi, hae]
  simp [initCLM_eLast]

theorem fderiv_globalNorthStereoChart_comp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {q : X} (hf : DifferentiableAt ℝ f q)
    (hq : f q = eLast d) :
    fderiv ℝ (globalNorthStereoChart (d := d) ∘ f) q =
      (1 / 8 : ℝ) • (initCLM d).comp (fderiv ℝ f q) := by
  have hc : DifferentiableAt ℝ (globalNorthStereoChart (d := d)) (f q) :=
    (contDiff_globalNorthStereoChart (d := d)).differentiable
      (by simp) |>.differentiableAt
  rw [fderiv_comp q hc hf, hq, fderiv_globalNorthStereoChart_eLast]
  ext v
  rfl

theorem norm_sq_diagonalGeneratorInput_northStereoChart
    {r : ℝ} (hr : 0 < r) {u : E} (hu : ‖u‖ = 1)
    (hz : -1 < vertC u) :
    ‖diagonalGeneratorInputCLM d (r • northStereoChart u)‖ ^ 2 =
      4 * r ^ 2 * (1 - vertC u) / (1 + vertC u) := by
  have hsplit := norm_sq_split u
  have hsplit' : ‖initCLM d u‖ ^ 2 + vertC u ^ 2 = 1 := by
    simpa [hu] using hsplit.symm
  have hplus : 0 < 1 + vertC u := by linarith
  have hpos : 0 < 4 * (1 + vertC u) := mul_pos (by norm_num) hplus
  rw [norm_diagonalGeneratorInputCLM, norm_smul, northStereoChart,
    norm_smul]
  simp only [Real.norm_eq_abs, abs_of_pos hr, abs_inv, abs_of_pos hpos]
  field_simp [hpos.ne', hplus.ne']
  nlinarith

theorem diagonalGeneratorInput_northStereoChart
    {r : ℝ} {u : E} (hz : 1 + vertC u ≠ 0) :
    diagonalGeneratorInputCLM d (r • northStereoChart u) =
      (2 * r / (1 + vertC u)) • embedCLM d (initCLM d u) := by
  rw [diagonalGeneratorInputCLM_apply]
  simp only [northStereoChart, smul_smul, map_smul]
  congr 1
  field_simp [hz]
  ring

/-- The positive denominator in the coordinate formula for stereographic
dilation by `r`. -/
def sphereDilationDenom (r : ℝ) (u : E) : ℝ :=
  r ^ 2 * (1 - vertC u) + (1 + vertC u)

/-- Stereographic dilation based at the south pole, in ambient coordinates.
For `r = 1` this is the identity. -/
def sphereDilationRaw (r : ℝ) (u : E) : E :=
  let den := sphereDilationDenom r u
  (2 * r / den) • embedCLM d (initCLM d u) +
    ((1 + vertC u - r ^ 2 * (1 - vertC u)) / den) • eLast d

theorem diagonalStereo_northStereoChart
    {r : ℝ} (hr : 0 < r) {u : E} (hu : ‖u‖ = 1)
    (hz : -1 < vertC u) :
    diagonalStereo d (r • northStereoChart u) =
      sphereDilationRaw r u := by
  have hplus : 0 < 1 + vertC u := by linarith
  have hminus : 0 ≤ 1 - vertC u := by
    have habs := abs_vertC_le_one hu
    linarith [le_of_max_le_left habs]
  have hden : 0 < r ^ 2 * (1 - vertC u) + (1 + vertC u) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg r) hminus) hplus
  rw [diagonalStereo, stereoInvFunAux_apply,
    norm_sq_diagonalGeneratorInput_northStereoChart hr hu hz,
    diagonalGeneratorInput_northStereoChart hplus.ne']
  have hbig :
      4 * r ^ 2 * (1 - vertC u) / (1 + vertC u) + 4 =
        4 * (r ^ 2 * (1 - vertC u) + (1 + vertC u)) /
          (1 + vertC u) := by
    field_simp [hplus.ne']
  have hbigInv :
      (4 * r ^ 2 * (1 - vertC u) / (1 + vertC u) + 4)⁻¹ =
        (1 + vertC u) /
          (4 * (r ^ 2 * (1 - vertC u) + (1 + vertC u))) := by
    rw [hbig]
    field_simp [hplus.ne', hden.ne']
  rw [hbigInv]
  have hhorizontal :
      (1 + vertC u) /
            (4 * (r ^ 2 * (1 - vertC u) + (1 + vertC u))) *
          (4 * (2 * r / (1 + vertC u))) =
        2 * r / (r ^ 2 * (1 - vertC u) + (1 + vertC u)) := by
    field_simp [hplus.ne', hden.ne'] <;> ring
  have hvertical :
      (1 + vertC u) /
            (4 * (r ^ 2 * (1 - vertC u) + (1 + vertC u))) *
          (-(4 * r ^ 2 * (1 - vertC u) / (1 + vertC u) - 4)) =
        (1 + vertC u - r ^ 2 * (1 - vertC u)) /
          (r ^ 2 * (1 - vertC u) + (1 + vertC u)) := by
    field_simp [hplus.ne', hden.ne'] <;> ring
  unfold sphereDilationRaw sphereDilationDenom
  dsimp only
  calc
    _ = ((1 + vertC u) /
              (4 * (r ^ 2 * (1 - vertC u) + (1 + vertC u))) *
            (4 * (2 * r / (1 + vertC u)))) •
          embedCLM d (initCLM d u) +
        ((1 + vertC u) /
              (4 * (r ^ 2 * (1 - vertC u) + (1 + vertC u))) *
            (-(4 * r ^ 2 * (1 - vertC u) / (1 + vertC u) - 4))) •
          eLast d := by module
    _ = _ := by rw [hhorizontal, hvertical]

theorem sphereDilationDenom_pos {r : ℝ} (hr : 0 < r) (u : E) (hu : ‖u‖ = 1) :
    0 < sphereDilationDenom r u := by
  have hz := abs_vertC_le_one hu
  have hleft : 0 ≤ 1 - vertC u := by linarith [le_of_max_le_left hz]
  have hright : 0 ≤ 1 + vertC u := by linarith [neg_le_of_abs_le hz]
  have hrsq : 0 < r ^ 2 := sq_pos_of_pos hr
  unfold sphereDilationDenom
  by_cases h : 1 - vertC u = 0
  · have : vertC u = 1 := by linarith
    rw [h, this]
    norm_num
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hrsq (lt_of_le_of_ne hleft (Ne.symm h))) hright

theorem sphereDilationRaw_eq_self (u : E) :
    sphereDilationRaw (d := d) 1 u = u := by
  rw [sphereDilationRaw]
  simp only [sphereDilationDenom, one_pow, one_mul]
  have hden : (1 - vertC u) + (1 + vertC u) = 2 := by ring
  rw [hden]
  simp only [mul_one, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rw [show (1 + vertC u - (1 - vertC u)) / 2 = vertC u by ring]
  exact (eq_embed_init_add u).symm

theorem norm_sphereDilationRaw {r : ℝ} (hr : 0 < r) (u : E) (hu : ‖u‖ = 1) :
    ‖sphereDilationRaw (d := d) r u‖ = 1 := by
  let z : ℝ := vertC u
  let den : ℝ := sphereDilationDenom r u
  have hden : 0 < den := sphereDilationDenom_pos hr u hu
  have hsplit := norm_sq_split u
  have hembed : ‖embedCLM d (initCLM d u)‖ = ‖initCLM d u‖ := by
    exact DiagonalRegularValueData.norm_embedCLM (d := d) _
  have hz : vertC (embedCLM d (initCLM d u)) = 0 := by
    simp [vertC, embedCLM_apply_last]
  have hnormsq : ‖sphereDilationRaw (d := d) r u‖ ^ 2 = 1 := by
    rw [sphereDilationRaw, norm_sq_split]
    simp only [map_add, map_smul, initCLM_embedCLM, initCLM_eLast,
      smul_zero, add_zero]
    rw [norm_smul, Real.norm_eq_abs]
    simp only [vertC, PiLp.add_apply, PiLp.smul_apply,
      embedCLM_apply_last, eLast, PiLp.single_apply, ite_eq_left, zero_add,
      smul_eq_mul]
    simp only [mul_zero, zero_add, mul_one, mul_pow]
    change
      |2 * r / den| ^ 2 * ‖initCLM d u‖ ^ 2 +
          (((1 + z - r ^ 2 * (1 - z)) / den)) ^ 2 = 1
    have hsplit' : ‖initCLM d u‖ ^ 2 + z ^ 2 = 1 := by
      simpa [z, hu] using hsplit.symm
    have hden' : den = r ^ 2 * (1 - z) + (1 + z) := rfl
    have hden_ne : r ^ 2 * (1 - z) + (1 + z) ≠ 0 := by
      rw [← hden']
      exact hden.ne'
    rw [sq_abs, hden']
    field_simp [hden_ne]
    nlinarith
  have hn : 0 ≤ ‖sphereDilationRaw (d := d) r u‖ := norm_nonneg _
  nlinarith

/-- Stereographic dilation as a self-map of the unit sphere. -/
def sphereDilation (r : ℝ) (hr : 0 < r) : UnitSphere E → UnitSphere E :=
  fun u => ⟨sphereDilationRaw r (u : E),
    mem_sphere_zero_iff_norm.mpr
      (norm_sphereDilationRaw (d := d) (r := r) hr (u : E)
        (UnitSphere.norm_coe u))⟩

@[simp] theorem sphereDilation_coe (r : ℝ) (hr : 0 < r) (u : UnitSphere E) :
    (sphereDilation (d := d) r hr u : E) = sphereDilationRaw r u :=
  rfl

theorem vertC_sphereDilation (r : ℝ) (hr : 0 < r) (u : UnitSphere E) :
    vertC (sphereDilation (d := d) r hr u : E) =
      (1 + vertC (u : E) - r ^ 2 * (1 - vertC (u : E))) /
        sphereDilationDenom r (u : E) := by
  rw [sphereDilation_coe]
  unfold sphereDilationRaw
  dsimp only
  simp [vertC, sphereDilationDenom, embedCLM_apply_last, eLast]

theorem diagonalGeneratorMap_northStereoChart
    {r : ℝ} (hr : 0 < r) (u : UnitSphere E)
    (hz : -1 < vertC (u : E)) :
    diagonalGeneratorMap d (r • northStereoChart (u : E)) =
      plateauMap d (sphereDilation (d := d) r hr u) := by
  apply Subtype.ext
  rw [diagonalGeneratorMap_coe, plateauMap_coe]
  unfold diagonalGeneratorRaw
  rw [diagonalStereo_northStereoChart hr (UnitSphere.norm_coe u) hz,
    sphereDilation_coe]

@[simp] theorem sphereDilation_one (u : UnitSphere E) :
    sphereDilation (d := d) 1 (by norm_num) u = u := by
  apply Subtype.ext
  exact sphereDilationRaw_eq_self (d := d) (u : E)

theorem continuous_sphereDilation (r : ℝ) (hr : 0 < r) :
    Continuous (sphereDilation (d := d) r hr) := by
  unfold sphereDilation
  apply Continuous.subtype_mk
  have hz : Continuous fun u : UnitSphere E => vertC (u : E) :=
    contDiff_vertC.continuous.comp continuous_subtype_val
  have hden : Continuous fun u : UnitSphere E =>
      sphereDilationDenom r (u : E) := by
    unfold sphereDilationDenom
    fun_prop
  have hden_ne : ∀ u : UnitSphere E,
      sphereDilationDenom r (u : E) ≠ 0 := fun u =>
    (sphereDilationDenom_pos hr (u : E) (UnitSphere.norm_coe u)).ne'
  unfold sphereDilationRaw
  dsimp only
  apply Continuous.add
  · exact ((continuous_const.mul continuous_const).div hden hden_ne).smul
      ((embedCLM d).continuous.comp
        ((initCLM d).continuous.comp continuous_subtype_val))
  · exact (((continuous_const.add hz).sub
        (continuous_const.mul (continuous_const.sub hz))).div hden hden_ne).smul
      continuous_const

@[simp] theorem sphereDilation_north (r : ℝ) (hr : 0 < r) :
    sphereDilation (d := d) r hr ptNorthPole = ptNorthPole := by
  apply Subtype.ext
  simp [sphereDilation, sphereDilationRaw, sphereDilationDenom,
    ptNorthPole_coe, vertC_eLast, initCLM_eLast]

@[simp] theorem sphereDilation_south (r : ℝ) (hr : 0 < r) :
    sphereDilation (d := d) r hr (southPole d) = southPole d := by
  apply Subtype.ext
  have hr0 : r ≠ 0 := hr.ne'
  have hv : vertC (-eLast d) = (-1 : ℝ) := by
    simp [vertC, eLast]
  have hcoef :
      (1 + (-1 : ℝ) - r ^ 2 * (1 - (-1 : ℝ))) /
          (r ^ 2 * (1 - (-1 : ℝ)) + (1 + (-1 : ℝ))) = -1 := by
    field_simp [hr0]
    ring
  change sphereDilationRaw r (-eLast d) = -eLast d
  unfold sphereDilationRaw
  dsimp only
  rw [hv]
  simp only [sphereDilationDenom, map_neg, initCLM_eLast, neg_zero,
    map_zero, smul_zero, zero_add]
  rw [hv]
  rw [hcoef]
  simp

/-- A positive stereographic dilation has exactly the same north-pole fiber
as the identity. -/
theorem sphereDilation_eq_ptNorthPole_iff (r : ℝ) (hr : 0 < r)
    (u : UnitSphere E) :
    sphereDilation (d := d) r hr u = ptNorthPole ↔ u = ptNorthPole := by
  constructor
  · intro hu
    have hv : vertC (sphereDilation (d := d) r hr u : E) = 1 := by
      have h := congrArg (fun v : UnitSphere E => vertC (v : E)) hu
      simpa [ptNorthPole_coe, vertC_eLast] using h
    rw [vertC_sphereDilation] at hv
    have hden := sphereDilationDenom_pos hr (u : E) (UnitSphere.norm_coe u)
    have heq := (div_eq_one_iff_eq hden.ne').mp hv
    have hz : vertC (u : E) = 1 := by
      unfold sphereDilationDenom at heq
      nlinarith [sq_pos_of_pos hr]
    have hsplit := norm_sq_split (u : E)
    have hinormsq : ‖initCLM d (u : E)‖ ^ 2 = 0 := by
      rw [UnitSphere.norm_coe, hz] at hsplit
      nlinarith
    have hinorm : ‖initCLM d (u : E)‖ = 0 := by
      nlinarith [norm_nonneg (initCLM d (u : E))]
    have hi : initCLM d (u : E) = 0 := norm_eq_zero.mp hinorm
    apply Subtype.ext
    rw [ptNorthPole_coe]
    calc
      (u : E) = embedCLM d (initCLM d (u : E)) +
          vertC (u : E) • eLast d := eq_embed_init_add _
      _ = eLast d := by rw [hi, hz]; simp
  · rintro rfl
    exact sphereDilation_north r hr

/-- The straight positive path of dilation factors from `1` to `r`. -/
def sphereDilationRadius (r : ℝ) (s : I) : ℝ :=
  (1 - (s : ℝ)) + (s : ℝ) * r

theorem sphereDilationRadius_pos {r : ℝ} (hr : 0 < r) (s : I) :
    0 < sphereDilationRadius r s := by
  unfold sphereDilationRadius
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · exact add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg s.property.1 hr.le)
  · exact add_pos_of_nonneg_of_pos (by linarith [s.property.2])
      (mul_pos (by linarith) hr)

@[simp] theorem sphereDilationRadius_zero (r : ℝ) :
    sphereDilationRadius r 0 = 1 := by
  simp [sphereDilationRadius]

@[simp] theorem sphereDilationRadius_one (r : ℝ) :
    sphereDilationRadius r 1 = r := by
  simp [sphereDilationRadius]

/-- The dilation bundled as a continuous based self-map of the sphere. -/
def sphereDilationCM (r : ℝ) (hr : 0 < r) :
    C(UnitSphere E, UnitSphere E) :=
  ⟨sphereDilation r hr, continuous_sphereDilation r hr⟩

/-- Stereographic dilation through positive factors is based-homotopic to the
identity. -/
def sphereDilationHomotopy (r : ℝ) (hr : 0 < r) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (UnitSphere E))
      (sphereDilationCM (d := d) r hr) ({southPole d} : Set (UnitSphere E)) where
  toFun su := sphereDilation (sphereDilationRadius r su.1)
    (sphereDilationRadius_pos hr su.1) su.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hs : Continuous fun su : I × UnitSphere E =>
        sphereDilationRadius r su.1 := by
      unfold sphereDilationRadius
      fun_prop
    have hu : Continuous fun su : I × UnitSphere E => (su.2 : E) :=
      continuous_subtype_val.comp continuous_snd
    have hz : Continuous fun su : I × UnitSphere E => vertC (su.2 : E) :=
      contDiff_vertC.continuous.comp hu
    have hden : Continuous fun su : I × UnitSphere E =>
        sphereDilationDenom (sphereDilationRadius r su.1) (su.2 : E) := by
      unfold sphereDilationDenom
      fun_prop
    have hden_ne : ∀ su : I × UnitSphere E,
        sphereDilationDenom (sphereDilationRadius r su.1) (su.2 : E) ≠ 0 :=
      fun su => (sphereDilationDenom_pos (sphereDilationRadius_pos hr su.1)
        (su.2 : E) (UnitSphere.norm_coe su.2)).ne'
    unfold sphereDilationRaw
    dsimp only
    apply Continuous.add
    · exact ((continuous_const.mul hs).div hden hden_ne).smul
        ((embedCLM d).continuous.comp ((initCLM d).continuous.comp hu))
    · exact (((continuous_const.add hz).sub
          ((hs.pow 2).mul (continuous_const.sub hz))).div hden hden_ne).smul
        continuous_const
  map_zero_left u := by
    simpa using sphereDilation_one (d := d) u
  map_one_left u := by
    apply Subtype.ext
    simp only [sphereDilationRadius_one]
    change sphereDilationRaw r (u : E) = sphereDilationRaw r (u : E)
    rfl
  prop' s u hu := by
    rw [Set.mem_singleton_iff] at hu
    subst u
    change sphereDilation (sphereDilationRadius r s)
      (sphereDilationRadius_pos hr s) (southPole d) = southPole d
    exact sphereDilation_south _ _

/-! ## Pinching a based cubical sphere map -/

/-- First dilate stereographically and then apply the southern plateau. -/
def spherePinchedLoop {N : Type*}
    (p : Ω^ N (UnitSphere E) (southPole d))
    (r : ℝ) (hr : 0 < r) :
    Ω^ N (UnitSphere E) (southPole d) :=
  genLoopMap (plateauMap d) plateauMap_southPole
    (genLoopMap (sphereDilationCM (d := d) r hr)
      (sphereDilation_south r hr) p)

@[simp] theorem spherePinchedLoop_apply {N : Type*}
    (p : Ω^ N (UnitSphere E) (southPole d))
    (r : ℝ) (hr : 0 < r) (t : I^N) :
    spherePinchedLoop p r hr t =
      plateauMap d (sphereDilation (d := d) r hr (p t)) :=
  rfl

/-- Pinching preserves the north-pole fiber pointwise. -/
theorem spherePinchedLoop_eq_ptNorthPole_iff {N : Type*}
    (p : Ω^ N (UnitSphere E) (southPole d))
    (r : ℝ) (hr : 0 < r) (t : I^N) :
    spherePinchedLoop p r hr t = ptNorthPole ↔ p t = ptNorthPole := by
  rw [spherePinchedLoop_apply, plateauMap_eq_ptNorthPole_iff,
    sphereDilation_eq_ptNorthPole_iff]

theorem homotopic_spherePinchedLoop {N : Type*}
    (p : Ω^ N (UnitSphere E) (southPole d))
    (r : ℝ) (hr : 0 < r) :
    GenLoop.Homotopic p (spherePinchedLoop p r hr) := by
  let q := genLoopMap (sphereDilationCM (d := d) r hr)
    (sphereDilation_south r hr) p
  have hpd : GenLoop.Homotopic p q :=
    genLoopMap_homotopic_of_homotopicRel
      (ContinuousMap.id (UnitSphere E))
      (sphereDilationCM (d := d) r hr) rfl
      (sphereDilation_south r hr) ⟨sphereDilationHomotopy r hr⟩ p
  have hplateau : GenLoop.Homotopic
      (genLoopMap (plateauMap d) plateauMap_southPole q) q :=
    genLoopMap_homotopic_of_homotopicRel
      (plateauMap d) (ContinuousMap.id (UnitSphere E))
      plateauMap_southPole rfl plateauMap_homotopicRel_id q
  exact hpd.trans hplateau.symm

theorem spherePinchedLoop_eq_diagonalGeneratorMap {N : Type*}
    (p : Ω^ N (UnitSphere E) (southPole d))
    {r : ℝ} (hr : 0 < r) (t : I^N)
    (hz : -1 < vertC (p t : E)) :
    spherePinchedLoop p r hr t =
      diagonalGeneratorMap d (r • northStereoChart (p t : E)) := by
  rw [spherePinchedLoop_apply]
  exact (diagonalGeneratorMap_northStereoChart hr (p t) hz).symm

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
