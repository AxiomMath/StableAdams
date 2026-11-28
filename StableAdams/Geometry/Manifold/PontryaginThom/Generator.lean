module

public import StableAdams.Geometry.Manifold.PontryaginThom.ThomCollapse
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# An explicit generator in equal dimensions

We compactify `ℝ^d` by inverse stereographic projection from the south pole and
then apply the smooth southern plateau.  The resulting sphere map is exactly the
south pole outside the ball of radius `1 / 2`.  Pulling it back along the cube
coordinates centred at `(1 / 2, …, 1 / 2)` therefore gives a based cubical loop.

The north pole has the cube centre as its unique preimage.  In the horizontal
chart at that point the derivative is `8 • id`, so it is invertible and has
positive determinant.  The final declarations package the loop, its homotopy
class, and the inverse representative obtained with `GenLoop.symmAt`.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Topology.Homotopy Filter

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

open DiagonalRegularValueData

/-! ## The smooth compactification of Euclidean space -/

/-- The scaled horizontal inclusion used before inverse stereographic projection. -/
def diagonalGeneratorInputCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (embedCLM d).comp ((8 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))

@[simp] lemma diagonalGeneratorInputCLM_apply (x : D) :
    diagonalGeneratorInputCLM d x = embedCLM d ((8 : ℝ) • x) := by
  rfl

lemma diagonalGeneratorInput_mem_orthogonal (x : D) :
    diagonalGeneratorInputCLM d x ∈ (ℝ ∙ (-eLast d)).orthogonal := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [inner_eLast_left, vertC]

/-- Inverse stereographic projection from the south pole, with scale factor `8`. -/
def diagonalStereo (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  stereoInvFunAux (-eLast d) (diagonalGeneratorInputCLM d x)

lemma diagonalStereo_mem_sphere (x : D) :
    diagonalStereo d x ∈ sphere (0 : E) 1 := by
  exact stereoInvFunAux_mem (by rw [norm_neg, norm_eLast])
    (diagonalGeneratorInput_mem_orthogonal x)

lemma norm_diagonalStereo (x : D) : ‖diagonalStereo d x‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (diagonalStereo_mem_sphere x)

lemma contDiff_diagonalStereo : ContDiff ℝ ∞ (diagonalStereo d) := by
  exact contDiff_stereoInvFunAux.comp (diagonalGeneratorInputCLM d).contDiff

/-- The unnormalized plateaued stereographic map. -/
def diagonalGeneratorRaw (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  plateauAux (diagonalStereo d x)

lemma contDiff_diagonalGeneratorRaw :
    ContDiff ℝ ∞ (diagonalGeneratorRaw d) :=
  contDiff_plateauAux.comp contDiff_diagonalStereo

lemma diagonalGeneratorRaw_ne_zero (x : D) :
    diagonalGeneratorRaw d x ≠ 0 :=
  plateauAux_ne_zero (norm_diagonalStereo x)

/-- The compactly supported sphere map underlying the cubical generator. -/
def diagonalGeneratorMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    UnitSphere (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨‖diagonalGeneratorRaw d x‖⁻¹ • diagonalGeneratorRaw d x,
    mem_sphere_zero_iff_norm.mpr (norm_normalize (diagonalGeneratorRaw_ne_zero x))⟩

@[simp] lemma diagonalGeneratorMap_coe (x : D) :
    (diagonalGeneratorMap d x : E) =
      ‖diagonalGeneratorRaw d x‖⁻¹ • diagonalGeneratorRaw d x :=
  rfl

lemma contDiff_diagonalGeneratorMap :
    ContDiff ℝ ∞ fun x : D => (diagonalGeneratorMap d x : E) :=
  contDiff_normalize_comp contDiff_diagonalGeneratorRaw diagonalGeneratorRaw_ne_zero

lemma continuous_diagonalGeneratorMap :
    Continuous (diagonalGeneratorMap d) :=
  Continuous.subtype_mk contDiff_diagonalGeneratorMap.continuous _

/-- The compactified map as a continuous map. -/
def diagonalGeneratorCM (d : ℕ) :
    C(EuclideanSpace ℝ (Fin d), UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) :=
  ⟨diagonalGeneratorMap d, continuous_diagonalGeneratorMap⟩

@[simp] lemma diagonalStereo_zero (d : ℕ) :
    diagonalStereo d 0 = eLast d := by
  simp [diagonalStereo, stereoInvFunAux_apply]

@[simp] lemma diagonalGeneratorRaw_zero (d : ℕ) :
    diagonalGeneratorRaw d 0 = eLast d := by
  rw [diagonalGeneratorRaw, diagonalStereo_zero]
  exact plateauAux_of_ge (by rw [vertC_eLast]; norm_num)

@[simp] theorem diagonalGeneratorMap_zero (d : ℕ) :
    diagonalGeneratorMap d 0 = ptNorthPole := by
  apply Subtype.ext
  rw [diagonalGeneratorMap_coe, diagonalGeneratorRaw_zero, ptNorthPole_coe, norm_eLast]
  simp

lemma vertC_diagonalStereo (x : D) :
    vertC (diagonalStereo d x) =
      (4 - ‖diagonalGeneratorInputCLM d x‖ ^ 2) /
        (‖diagonalGeneratorInputCLM d x‖ ^ 2 + 4) := by
  rw [diagonalStereo, stereoInvFunAux_apply]
  simp only [vertC, PiLp.smul_apply, PiLp.add_apply, diagonalGeneratorInputCLM_apply,
    embedCLM_apply_last, PiLp.neg_apply, eLast, PiLp.single_apply, ite_eq_left]
  rw [div_eq_mul_inv]
  ring

lemma norm_diagonalGeneratorInputCLM (x : D) :
    ‖diagonalGeneratorInputCLM d x‖ = 8 * ‖x‖ := by
  rw [diagonalGeneratorInputCLM_apply,
    DiagonalRegularValueData.norm_embedCLM (d := d), norm_smul, Real.norm_eq_abs]
  norm_num

/-- The smooth cutoff is literally the south pole outside a compact ball. -/
theorem diagonalGeneratorMap_eq_southPole_of_norm_ge {x : D}
    (hx : 1 / 2 ≤ ‖x‖) :
    diagonalGeneratorMap d x = southPole d := by
  have hinput : 4 ≤ ‖diagonalGeneratorInputCLM d x‖ := by
    rw [norm_diagonalGeneratorInputCLM]
    linarith
  have hden : 0 < ‖diagonalGeneratorInputCLM d x‖ ^ 2 + 4 := by positivity
  have hvert : vertC (diagonalStereo d x) ≤ -(1 / 2) := by
    rw [vertC_diagonalStereo, div_le_iff₀ hden]
    nlinarith [sq_nonneg ‖diagonalGeneratorInputCLM d x‖]
  apply Subtype.ext
  rw [diagonalGeneratorMap_coe, diagonalGeneratorRaw,
    plateauAux_of_le hvert, southPole_coe, norm_neg, norm_eLast]
  simp

/-! ## The exact northern fiber -/

lemma vertC_plateauAux_eq (u : E) :
    vertC (plateauAux u) = plateauB (vertC u) := by
  simp [plateauAux, vertC, eLast]

lemma initCLM_diagonalStereo (x : D) :
    initCLM d (diagonalStereo d x) =
      (‖diagonalGeneratorInputCLM d x‖ ^ 2 + 4)⁻¹ •
        ((4 : ℝ) • ((8 : ℝ) • x)) := by
  rw [diagonalStereo, stereoInvFunAux_apply, map_smul, map_add, map_smul,
    map_smul, map_neg, diagonalGeneratorInputCLM_apply, initCLM_embedCLM,
    initCLM_eLast]
  simp

/-- The north pole occurs exactly at the Euclidean origin. -/
theorem diagonalGeneratorMap_eq_ptNorthPole_iff (x : D) :
    diagonalGeneratorMap d x = ptNorthPole ↔ x = 0 := by
  constructor
  · intro hx
    have hcoe : ‖diagonalGeneratorRaw d x‖⁻¹ • diagonalGeneratorRaw d x = eLast d := by
      exact congrArg Subtype.val hx
    have hnorm : 0 < ‖diagonalGeneratorRaw d x‖ :=
      norm_pos_iff.mpr (diagonalGeneratorRaw_ne_zero x)
    have hraw : diagonalGeneratorRaw d x =
        ‖diagonalGeneratorRaw d x‖ • eLast d := by
      calc
        diagonalGeneratorRaw d x = ‖diagonalGeneratorRaw d x‖ •
            (‖diagonalGeneratorRaw d x‖⁻¹ • diagonalGeneratorRaw d x) := by
              rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
        _ = ‖diagonalGeneratorRaw d x‖ • eLast d := by rw [hcoe]
    have hvraw : 0 < vertC (diagonalGeneratorRaw d x) := by
      rw [hraw]
      change 0 < ‖diagonalGeneratorRaw d x‖ * vertC (eLast d)
      rw [vertC_eLast, mul_one]
      exact hnorm
    have hu : ‖diagonalStereo d x‖ = 1 := norm_diagonalStereo x
    have htlow : -1 ≤ vertC (diagonalStereo d x) :=
      neg_le_of_abs_le (abs_vertC_le_one hu)
    have hprofile : 0 < plateauB (vertC (diagonalStereo d x)) := by
      simpa [diagonalGeneratorRaw, vertC_plateauAux_eq] using hvraw
    have hone : 0 ≤ 1 + vertC (diagonalStereo d x) := by linarith
    have hmul : plateauA (vertC (diagonalStereo d x)) *
        (1 + vertC (diagonalStereo d x)) ≤
        1 + vertC (diagonalStereo d x) := by
      simpa using (mul_le_mul_of_nonneg_right
        (plateauA_le_one (vertC (diagonalStereo d x))) hone)
    have htpos : 0 < vertC (diagonalStereo d x) := by
      rw [plateauB] at hprofile
      linarith
    have hge : -(1 / 4) ≤ vertC (diagonalStereo d x) := by linarith
    have hstereo : diagonalStereo d x = eLast d := by
      rw [diagonalGeneratorRaw, plateauAux_of_ge hge,
        norm_diagonalStereo, inv_one, one_smul] at hcoe
      exact hcoe
    have hi := congrArg (initCLM d) hstereo
    rw [initCLM_diagonalStereo, initCLM_eLast] at hi
    simp only [smul_smul] at hi
    have hscalar :
        (‖diagonalGeneratorInputCLM d x‖ ^ 2 + 4)⁻¹ * (4 * 8) ≠ 0 := by
      positivity
    exact (smul_eq_zero.mp hi).resolve_left hscalar
  · rintro rfl
    exact diagonalGeneratorMap_zero d

/-! ## Centre the cube and obtain a based loop -/

/-- The centre `(1/2, …, 1/2)` of the unit cube. -/
def diagonalCubeCenter (d : ℕ) : I^(Fin d) :=
  fun _ => ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] lemma diagonalCubeCenter_apply (i : Fin d) :
    ((diagonalCubeCenter d i : I) : ℝ) = 1 / 2 :=
  rfl

/-- Cube coordinates translated so that the cube centre is the origin. -/
def diagonalCenteredCube (t : I^(Fin d)) : D :=
  WithLp.toLp 2 fun i => (t i : ℝ) - 1 / 2

@[simp] lemma diagonalCenteredCube_apply (t : I^(Fin d)) (i : Fin d) :
    diagonalCenteredCube t i = (t i : ℝ) - 1 / 2 :=
  rfl

lemma continuous_diagonalCenteredCube :
    Continuous (diagonalCenteredCube (d := d)) := by
  have h : diagonalCenteredCube (d := d) = fun t =>
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (t i : ℝ) - 1 / 2) := rfl
  rw [h]
  apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  exact (continuous_subtype_val.comp (continuous_apply i)).sub continuous_const

lemma diagonalCenteredCube_norm_ge_half_of_mem_boundary
    {t : I^(Fin d)} (ht : t ∈ Cube.boundary (Fin d)) :
    1 / 2 ≤ ‖diagonalCenteredCube t‖ := by
  obtain ⟨i, hi | hi⟩ := ht
  · have hcoord := PiLp.norm_apply_le (diagonalCenteredCube t) i
    rw [diagonalCenteredCube_apply, hi, Set.Icc.coe_zero, Real.norm_eq_abs] at hcoord
    norm_num at hcoord
    exact hcoord
  · have hcoord := PiLp.norm_apply_le (diagonalCenteredCube t) i
    rw [diagonalCenteredCube_apply, hi, Set.Icc.coe_one, Real.norm_eq_abs] at hcoord
    norm_num at hcoord
    exact hcoord

theorem diagonalGeneratorMap_cube_boundary {t : I^(Fin d)}
    (ht : t ∈ Cube.boundary (Fin d)) :
    diagonalGeneratorMap d (diagonalCenteredCube t) = southPole d :=
  diagonalGeneratorMap_eq_southPole_of_norm_ge
    (diagonalCenteredCube_norm_ge_half_of_mem_boundary ht)

/-- The explicit smooth cubical generator based at the south pole. -/
def diagonalGeneratorLoop (d : ℕ) :
    Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d) :=
  ⟨(diagonalGeneratorCM d).comp
      ⟨diagonalCenteredCube, continuous_diagonalCenteredCube⟩,
    fun _ ht => diagonalGeneratorMap_cube_boundary ht⟩

@[simp] lemma diagonalGeneratorLoop_apply (t : I^(Fin d)) :
    diagonalGeneratorLoop d t = diagonalGeneratorMap d (diagonalCenteredCube t) :=
  rfl

/-! ## Positive invertible derivative at the northern point -/

/-- Horizontal chart coordinates of the compactified Euclidean map. -/
def diagonalGeneratorHorizontal (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  initCLM d (diagonalGeneratorMap d x : EuclideanSpace ℝ (Fin (d + 1)))

lemma diagonalGeneratorMap_eventually_eq_diagonalStereo :
    Filter.EventuallyEq (𝓝 0)
      (fun x : D => (diagonalGeneratorMap d x : E)) (diagonalStereo d) := by
  have hc : ContinuousAt (fun x : D => vertC (diagonalStereo d x)) 0 :=
    (contDiff_vertC.comp contDiff_diagonalStereo).continuous.continuousAt
  have hevent : Filter.Eventually
      (fun x : D => (-(1 / 4) : ℝ) < vertC (diagonalStereo d x)) (𝓝 0) :=
    continuousAt_const.eventually_lt hc (by
      rw [diagonalStereo_zero, vertC_eLast]
      norm_num)
  filter_upwards [hevent] with x hx
  rw [diagonalGeneratorMap_coe, diagonalGeneratorRaw,
    plateauAux_of_ge hx.le, norm_diagonalStereo, inv_one, one_smul]

lemma diagonalGeneratorHorizontal_eventually_eq :
    Filter.EventuallyEq (𝓝 0) (diagonalGeneratorHorizontal d)
      (fun x : D => initCLM d (diagonalStereo d x)) := by
  filter_upwards [diagonalGeneratorMap_eventually_eq_diagonalStereo (d := d)] with x hx
  exact congrArg (initCLM d) hx

lemma hasFDerivAt_diagonalStereo :
    HasFDerivAt (diagonalStereo d)
      (diagonalGeneratorInputCLM d) 0 := by
  have houter : HasFDerivAt (stereoInvFunAux (-eLast d))
      (ContinuousLinearMap.id ℝ E) (diagonalGeneratorInputCLM d (0 : D)) := by
    simpa using hasFDerivAt_stereoInvFunAux (-eLast d)
  change HasFDerivAt
    (fun x : D => stereoInvFunAux (-eLast d) (diagonalGeneratorInputCLM d x))
    (diagonalGeneratorInputCLM d) 0
  exact houter.comp (0 : D) (diagonalGeneratorInputCLM d).hasFDerivAt

lemma diagonalGeneratorHorizontalDerivative_eq :
    (initCLM d).comp (diagonalGeneratorInputCLM d) =
      (8 : ℝ) • ContinuousLinearMap.id ℝ D := by
  ext x i
  simp [diagonalGeneratorInputCLM]

/-- In horizontal coordinates, the derivative at the unique northern point is
the positive scalar `8` times the identity. -/
theorem hasFDerivAt_diagonalGeneratorHorizontal :
    HasFDerivAt (diagonalGeneratorHorizontal d)
      ((8 : ℝ) • ContinuousLinearMap.id ℝ D) 0 := by
  have hs := (initCLM d).hasFDerivAt.comp
    (0 : D) (hasFDerivAt_diagonalStereo (d := d))
  rw [diagonalGeneratorHorizontalDerivative_eq] at hs
  exact hs.congr_of_eventuallyEq diagonalGeneratorHorizontal_eventually_eq

/-! ## The generator class and its inverse -/

/-- The homotopy class represented by the explicit cubical generator. -/
def diagonalGeneratorClass (d : ℕ) : DiagonalSpherePi d :=
  ⟦diagonalGeneratorLoop d⟧

/-- Reverse the first cube coordinate to obtain a representative of the inverse
class.  Positivity of `d` supplies that coordinate. -/
def diagonalGeneratorInverseLoop (hd : 0 < d) :
    Ω^ (Fin d) (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) (southPole d) :=
  GenLoop.symmAt ⟨0, hd⟩ (diagonalGeneratorLoop d)

/-- The class of the explicit reversed generator. -/
def diagonalGeneratorInverseClass (hd : 0 < d) : DiagonalSpherePi d :=
  ⟦diagonalGeneratorInverseLoop hd⟧

theorem diagonalGeneratorInverseClass_eq_inv (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    diagonalGeneratorInverseClass hd = (diagonalGeneratorClass d)⁻¹ := by
  let i : Fin d := ⟨0, hd⟩
  letI : Nonempty (Fin d) := ⟨i⟩
  exact (HomotopyGroup.inv_spec (i := i) (p := diagonalGeneratorLoop d)).symm

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
