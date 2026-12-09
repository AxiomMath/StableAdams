module

public import StableAdams.Geometry.Manifold.PontryaginThom.RegularFiber
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Geometry.Manifold.Sard.CriticalSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# Explicit inverse PT comparison in equal dimensions

The construction subtracts the chosen horizontal regular value only on the
northern cap, normalizes, and compares with the original plateaued representative
by a pointwise positive inner product.  Thus normalized straight chords give an
honest cubical homotopy.  Its north-pole fiber is exactly the finite northern
regular fiber from `DiagonalRegularValueData`.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ} {z : DiagonalSpherePi d}

namespace DiagonalRegularValueData

variable (B : DiagonalRegularValueData d z)

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- Northern cutoff: zero below latitude `-1/2`, one above `-1/4`. -/
def northCutoff (x : D) : ℝ := plateauA (vertC (B.northSource x))

lemma contDiff_northCutoff : ContDiff ℝ ∞ B.northCutoff :=
  contDiff_plateauA.comp (contDiff_vertC.comp B.contDiff_northSource)

/-- Unnormalized northern Thom collapse. -/
def northThomRaw (x : D) : E :=
  plateauAux (B.northSource x) - B.northCutoff x • embedCLM d B.y

lemma contDiff_northThomRaw : ContDiff ℝ ∞ B.northThomRaw :=
  (contDiff_plateauAux.comp B.contDiff_northSource).sub
    (B.contDiff_northCutoff.smul contDiff_const)

lemma norm_embedCLM (y : D) : ‖embedCLM d y‖ = ‖y‖ := by
  have hs : ‖embedCLM d y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum, Fin.sum_univ_castSucc]
    simp only [embedCLM_apply_castSucc, embedCLM_apply_last]
    norm_num
  nlinarith [norm_nonneg y, norm_nonneg (embedCLM d y)]

lemma inner_embedCLM_left (y : D) (u : E) :
    ⟪embedCLM d y, u⟫ = ⟪y, initCLM d u⟫ := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_castSucc,
    embedCLM_apply_castSucc, embedCLM_apply_last, initCLM_apply]

lemma inner_northThomRaw_source (x : D) :
    ⟪B.northThomRaw x, B.northSource x⟫ =
      plateauA (vertC (B.northSource x)) *
        (1 + vertC (B.northSource x) -
          ⟪B.y, initCLM d (B.northSource x)⟫) -
        vertC (B.northSource x) := by
  rw [northThomRaw, inner_sub_left, real_inner_smul_left,
    inner_plateauAux_self (B.norm_northSource x),
    inner_embedCLM_left (d := d), northCutoff]
  ring

lemma inner_northThomRaw_source_pos (x : D) :
    0 < ⟪B.northThomRaw x, B.northSource x⟫ := by
  rw [B.inner_northThomRaw_source]
  let u := B.northSource x
  let t := vertC u
  let h := initCLM d u
  have hu : ‖u‖ = 1 := B.norm_northSource x
  have ht_abs : |t| ≤ 1 := abs_vertC_le_one hu
  have ht_lower : -1 ≤ t := neg_le_of_abs_le ht_abs
  have hh : ‖h‖ ≤ 1 := by
    have hs := norm_sq_split u
    rw [hu] at hs
    have hh0 := norm_nonneg h
    nlinarith [sq_nonneg t]
  have hip_abs : |⟪B.y, h⟫| < 1 / 8 := by
    calc
      |⟪B.y, h⟫| ≤ ‖B.y‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖B.y‖ * 1 := mul_le_mul_of_nonneg_left hh (norm_nonneg B.y)
      _ < 1 / 8 := by simpa using B.norm_y_lt
  by_cases hlow : t ≤ -(1 / 2)
  · rw [plateauA_of_le hlow]
    linarith
  by_cases hhigh : -(1 / 4) ≤ t
  · rw [plateauA_of_ge hhigh]
    have hip_lt : ⟪B.y, h⟫ < 1 / 8 :=
      lt_of_le_of_lt (le_abs_self _) hip_abs
    linarith
  · have htneg : t < -(1 / 4) := lt_of_not_ge hhigh
    have httrans : -(1 / 2) < t := lt_of_not_ge hlow
    have hip_lt : ⟪B.y, h⟫ < 1 / 8 :=
      lt_of_le_of_lt (le_abs_self _) hip_abs
    have hbracket : 0 < 1 + t - ⟪B.y, h⟫ := by linarith
    have hprod : 0 ≤ plateauA t * (1 + t - ⟪B.y, h⟫) :=
      mul_nonneg (plateauA_nonneg t) hbracket.le
    linarith

lemma northThomRaw_ne_zero (x : D) : B.northThomRaw x ≠ 0 := by
  intro h
  have hp := B.inner_northThomRaw_source_pos x
  rw [h, inner_zero_left] at hp
  exact lt_irrefl 0 hp

/-- Normalized northern Thom collapse. -/
def northThom (x : D) : UnitSphere E :=
  ⟨‖B.northThomRaw x‖⁻¹ • B.northThomRaw x,
    mem_sphere_zero_iff_norm.mpr (norm_normalize (B.northThomRaw_ne_zero x))⟩

@[simp] lemma northThom_coe (x : D) :
    (B.northThom x : E) = ‖B.northThomRaw x‖⁻¹ • B.northThomRaw x := rfl

lemma contDiff_northThom : ContDiff ℝ ∞ fun x => (B.northThom x : E) :=
  contDiff_normalize_comp B.contDiff_northThomRaw B.northThomRaw_ne_zero

lemma continuous_northThom : Continuous B.northThom :=
  Continuous.subtype_mk B.contDiff_northThom.continuous _

def northThomCM : C(D, UnitSphere E) := ⟨B.northThom, B.continuous_northThom⟩

/-- Horizontal coordinates of the raw collapse. -/
lemma initCLM_northThomRaw (x : D) :
    initCLM d (B.northThomRaw x) =
      B.northCutoff x • (diagonalHMapE B.approx x - B.y) := by
  rw [northThomRaw, map_sub, map_smul, initCLM_embedCLM, plateauAux]
  simp only [map_add, map_smul, map_sub, initCLM_eLast, smul_zero,
    sub_zero, add_zero]
  change plateauA (vertC (B.northSource x)) • initCLM d (B.northSource x) -
      B.northCutoff x • B.y = _
  rw [northCutoff]
  exact (smul_sub _ _ _).symm

lemma northCutoff_of_northFiber {x : D} (hx : x ∈ B.northFiber) :
    B.northCutoff x = 1 := by
  change B.northSource x = northPoint B.y at hx
  rw [northCutoff, hx]
  exact plateauA_of_ge (by
    have := vertC_northPoint_pos B.norm_y_lt_one
    linarith)

lemma horizontalEquation_of_northFiber {x : D} (hx : x ∈ B.northFiber) :
    diagonalHMapE B.approx x - B.y = 0 :=
  sub_eq_zero.mpr (B.northFiber_subset_horizontal hx)

theorem fderiv_initCLM_northThomRaw_of_northFiber {x : D}
    (hx : x ∈ B.northFiber) :
    fderiv ℝ (fun q => initCLM d (B.northThomRaw q)) x =
      fderiv ℝ (diagonalHMapE B.approx) x := by
  have hfun : (fun q => initCLM d (B.northThomRaw q)) =
      fun q => B.northCutoff q • (diagonalHMapE B.approx q - B.y) := by
    funext q
    exact B.initCLM_northThomRaw q
  rw [hfun]
  have hcd : DifferentiableAt ℝ B.northCutoff x :=
    B.contDiff_northCutoff.differentiable infty_ne_zero |>.differentiableAt
  have hgd : DifferentiableAt ℝ (fun q => diagonalHMapE B.approx q - B.y) x :=
    ((contDiff_diagonalHMapE B.approx).sub contDiff_const).differentiable
      infty_ne_zero |>.differentiableAt
  rw [fderiv_fun_smul hcd hgd, B.horizontalEquation_of_northFiber hx,
    B.northCutoff_of_northFiber hx]
  simpa using (fderiv_sub_const (𝕜 := ℝ) (f := diagonalHMapE B.approx)
    (x := x) B.y)

/-- Target north pole. -/
def ptNorthPole : UnitSphere E :=
  ⟨eLast d, by rw [mem_sphere_zero_iff_norm, norm_eLast]⟩

@[simp] lemma ptNorthPole_coe : (ptNorthPole (d := d) : E) = eLast d := rfl

lemma sqrt_one_sub_norm_y_sq_pos : 0 < Real.sqrt (1 - ‖B.y‖ ^ 2) := by
  apply Real.sqrt_pos.mpr
  have h0 := norm_nonneg B.y
  have h1 := B.norm_y_lt_one
  nlinarith

lemma northThomRaw_of_northFiber {x : D} (hx : x ∈ B.northFiber) :
    B.northThomRaw x = Real.sqrt (1 - ‖B.y‖ ^ 2) • eLast d := by
  have hsrc : B.northSource x = northPoint B.y := hx
  have hcut := B.northCutoff_of_northFiber hx
  have hge : -(1 / 4) ≤ vertC (B.northSource x) := by
    rw [hsrc]
    have := vertC_northPoint_pos B.norm_y_lt_one
    linarith
  rw [northThomRaw, plateauAux_of_ge hge, hcut, one_smul, hsrc, northPoint]
  module

theorem northThom_of_northFiber {x : D} (hx : x ∈ B.northFiber) :
    B.northThom x = ptNorthPole := by
  apply Subtype.ext
  rw [northThom_coe, B.northThomRaw_of_northFiber hx, ptNorthPole_coe,
    norm_smul, norm_eLast, mul_one, Real.norm_eq_abs,
    abs_of_pos B.sqrt_one_sub_norm_y_sq_pos]
  rw [inv_smul_smul₀ B.sqrt_one_sub_norm_y_sq_pos.ne']

/-- Exact north-pole fiber theorem. -/
theorem northThom_eq_ptNorthPole_iff (x : D) :
    B.northThom x = ptNorthPole ↔ x ∈ B.northFiber := by
  constructor
  · intro hc
    have hnorm : 0 < ‖B.northThomRaw x‖ :=
      norm_pos_iff.mpr (B.northThomRaw_ne_zero x)
    have hcoe : ‖B.northThomRaw x‖⁻¹ • B.northThomRaw x = eLast d := by
      have := congrArg Subtype.val hc
      simpa [northThom_coe, ptNorthPole_coe] using this
    have hraw : B.northThomRaw x = ‖B.northThomRaw x‖ • eLast d := by
      calc
        B.northThomRaw x = ‖B.northThomRaw x‖ •
            (‖B.northThomRaw x‖⁻¹ • B.northThomRaw x) := by
              rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
        _ = ‖B.northThomRaw x‖ • eLast d := by rw [hcoe]
    have hpair := B.inner_northThomRaw_source_pos x
    rw [hraw, real_inner_smul_left, inner_eLast_left] at hpair
    have ht : 0 < vertC (B.northSource x) := by
      have hn := norm_nonneg (B.northThomRaw x)
      nlinarith
    have hcut : B.northCutoff x = 1 := by
      rw [northCutoff]
      exact plateauA_of_ge (by linarith)
    have hinit : initCLM d (B.northThomRaw x) = 0 := by
      rw [hraw, map_smul, initCLM_eLast, smul_zero]
    rw [B.initCLM_northThomRaw, hcut, one_smul] at hinit
    have hhor : initCLM d (B.northSource x) = B.y := by
      exact sub_eq_zero.mp hinit
    rcases (init_eq_iff (B.norm_northSource x) B.y).mp hhor with hn | hs
    · exact hn
    · exfalso
      rw [hs] at ht
      exact (not_lt_of_ge (le_of_lt (vertC_southPointOf_neg B.norm_y_lt_one))) ht
  · exact B.northThom_of_northFiber

lemma northThomRaw_of_southCap {x : D}
    (hx : vertC (B.northSource x) ≤ -(1 / 2)) :
    B.northThomRaw x = -eLast d := by
  rw [northThomRaw, plateauAux_of_le hx, northCutoff, plateauA_of_le hx]
  simp

theorem northThom_of_southCap {x : D}
    (hx : vertC (B.northSource x) ≤ -(1 / 2)) :
    B.northThom x = southPole d := by
  apply Subtype.ext
  rw [northThom_coe, B.northThomRaw_of_southCap hx, southPole_coe,
    norm_neg, norm_eLast]
  simp

/-- Embed the unit cube in the Euclidean domain. -/
def cubeToDiagonalDomain (t : I^(Fin d)) : D :=
  WithLp.toLp 2 fun i => (t i : ℝ)

@[simp] lemma cubeToDiagonalDomain_apply (t : I^(Fin d)) (i : Fin d) :
    cubeToDiagonalDomain t i = (t i : ℝ) := rfl

lemma continuous_cubeToDiagonalDomain :
    Continuous (cubeToDiagonalDomain (d := d)) := by
  have h : cubeToDiagonalDomain (d := d) = fun t =>
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (t i : ℝ)) := rfl
  rw [h]
  apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (continuous_apply i)

lemma northSource_cube (t : I^(Fin d)) :
    B.northSource (cubeToDiagonalDomain t) =
      diagonalNPrep B.approx (fun i => (t i : ℝ)) := rfl

lemma northSource_cube_boundary {t : I^(Fin d)}
    (ht : t ∈ Cube.boundary (Fin d)) :
    B.northSource (cubeToDiagonalDomain t) = -eLast d := by
  rw [B.northSource_cube]
  exact diagonalNPrep_of_mem_collar B.approx (coords_mem_closedAmbientCollar ht)

theorem northThom_cube_boundary {t : I^(Fin d)}
    (ht : t ∈ Cube.boundary (Fin d)) :
    B.northThom (cubeToDiagonalDomain t) = southPole d := by
  apply B.northThom_of_southCap
  rw [B.northSource_cube_boundary ht]
  show (-eLast d) (Fin.last d) ≤ -(1 / 2 : ℝ)
  simp [eLast]
  norm_num

/-- Cubical loop of the northern Thom collapse. -/
def northThomLoop :
    Ω^ (Fin d) (UnitSphere E) (southPole d) :=
  ⟨B.northThomCM.comp
      ⟨cubeToDiagonalDomain, continuous_cubeToDiagonalDomain⟩,
    fun _ ht => B.northThom_cube_boundary ht⟩

@[simp] lemma northThomLoop_apply (t : I^(Fin d)) :
    B.northThomLoop t = B.northThom (cubeToDiagonalDomain t) := rfl

/-- Original source packaged as a sphere point. -/
def northSourcePoint (x : D) : UnitSphere E :=
  ⟨B.northSource x, mem_sphere_zero_iff_norm.mpr (B.norm_northSource x)⟩

@[simp] lemma northSourcePoint_coe (x : D) :
    (B.northSourcePoint x : E) = B.northSource x := rfl

lemma inner_northThom_source_pos (x : D) :
    0 < ⟪(B.northThom x : E), B.northSource x⟫ := by
  rw [northThom_coe, real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (B.northThomRaw_ne_zero x)))
    (B.inner_northThomRaw_source_pos x)

lemma northSourcePoint_ne_neg_northThom (x : D) :
    B.northSourcePoint x ≠ -B.northThom x := by
  intro hc
  have hcoe : B.northSource x = -(B.northThom x : E) := by
    have := congrArg Subtype.val hc
    simpa [northSourcePoint_coe, coe_neg_sphere] using this
  have hp := B.inner_northThom_source_pos x
  rw [hcoe, inner_neg_right, real_inner_self_eq_norm_sq,
    UnitSphere.norm_coe] at hp
  norm_num at hp

lemma dist_northSourcePoint_northThom_lt_two (x : D) :
    dist (B.northSourcePoint x) (B.northThom x) < 2 :=
  dist_lt_two_of_ne_neg _ _ (B.northSourcePoint_ne_neg_northThom x)

lemma prepLoop_eq_northSourcePoint (t : I^(Fin d)) :
    diagonalPrepLoop B.approx t =
      B.northSourcePoint (cubeToDiagonalDomain t) := by
  apply Subtype.ext
  rw [diagonalPrepLoop_coe, northSourcePoint_coe, B.northSource_cube]

lemma dist_prepLoop_northThomLoop_lt_two (t : I^(Fin d)) :
    dist (diagonalPrepLoop B.approx t) (B.northThomLoop t) < 2 := by
  rw [B.prepLoop_eq_northSourcePoint, northThomLoop_apply]
  exact B.dist_northSourcePoint_northThom_lt_two _

def prepLoopToNorthThomHomotopy :
    ContinuousMap.HomotopyRel (diagonalPrepLoop B.approx).1 B.northThomLoop.1
      (Cube.boundary (Fin d)) :=
  chordHomotopyRel (diagonalPrepLoop B.approx).1 B.northThomLoop.1
    B.dist_prepLoop_northThomLoop_lt_two (Cube.boundary (Fin d)) fun t ht =>
      ((diagonalPrepLoop B.approx).2 t ht).trans (B.northThomLoop.2 t ht).symm

theorem prepLoop_homotopic_northThomLoop :
    GenLoop.Homotopic (diagonalPrepLoop B.approx) B.northThomLoop :=
  ⟨B.prepLoopToNorthThomHomotopy⟩

/-- The explicit collapse represents the original homotopy class. -/
theorem northThomLoop_class_eq :
    (⟦B.northThomLoop⟧ : DiagonalSpherePi d) = z := by
  have hcollapse : (⟦B.northThomLoop⟧ : DiagonalSpherePi d) =
      (⟦diagonalPrepLoop B.approx⟧ : DiagonalSpherePi d) :=
    (Quotient.sound B.prepLoop_homotopic_northThomLoop).symm
  have hsource : (⟦diagonalPrepLoop B.approx⟧ : DiagonalSpherePi d) = z :=
    DiagonalRegularValueData.prepLoop_class_eq B
  exact Eq.trans hcollapse hsource

end DiagonalRegularValueData

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
