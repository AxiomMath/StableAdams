module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Geometry.Manifold.PontryaginThom.SphereCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section



/-!
# A differential-form detector for diagonal sphere classes

This file develops the analytic invariant used to prove that the explicit
diagonal generator has infinite order.  We use a smooth ambient `d`-form
supported near the north pole.  Its pullback by a smooth sphere-valued map is
closed: the derivative takes values in the `d`-dimensional tangent hyperplane,
so every alternating `(d+1)`-form vanishes on it.

The later sections combine this observation with Mathlib's cubical divergence
theorem and relative smooth approximation of homotopies.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace ContDiff
open Metric Set Function Topology.Homotopy Filter

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-! ## The horizontal ambient volume form -/

/-- The orientation on horizontal Euclidean space determined by its standard
orthonormal basis. -/
def horizontalOrientation (d : ℕ) :
    Orientation ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation

/-- The standard horizontal volume form, bundled as a continuous alternating
map. -/
def horizontalVolumeForm (d : ℕ) :
    EuclideanSpace ℝ (Fin d) [⋀^Fin d]→L[ℝ] ℝ := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ((horizontalOrientation d).volumeForm).mkContinuous 1 fun v => by
    simpa only [Real.norm_eq_abs, one_mul] using
      (horizontalOrientation d).abs_volumeForm_apply_le v

/-- Pull the horizontal volume form back to the ambient `(d+1)`-space by the
projection which forgets the last coordinate. -/
def ambientHorizontalVolumeForm (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin d]→L[ℝ] ℝ :=
  (horizontalVolumeForm d).compContinuousLinearMap (initCLM d)

/-- A bump-weighted ambient horizontal form. -/
def weightedHorizontalForm (weight : E → ℝ) (x : E) :
    E [⋀^Fin d]→L[ℝ] ℝ :=
  weight x • ambientHorizontalVolumeForm d

theorem contDiff_weightedHorizontalForm {weight : E → ℝ}
    (hweight : ContDiff ℝ ∞ weight) :
    ContDiff ℝ ∞ (weightedHorizontalForm (d := d) weight) :=
  hweight.smul contDiff_const

/-! ## Pullbacks along sphere-valued maps are closed -/

/-- The unbundled pullback of an ambient differential form. -/
def pullbackForm {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (omega : E → E [⋀^Fin m]→L[ℝ] ℝ) (f : X → E) (x : X) :
    X [⋀^Fin m]→L[ℝ] ℝ :=
  (omega (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- A derivative of a norm-one map is orthogonal to the value of the map. -/
theorem inner_fderiv_eq_zero_of_norm_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} (hf : Differentiable ℝ f) (hnorm : ∀ x, ‖f x‖ = 1)
    (x : X) (v : X) :
    inner ℝ (f x) (fderiv ℝ f x v) = 0 := by
  let c : ℝ → X := fun t => x + t • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using (hasDerivAt_id (x := (0 : ℝ))).smul_const v |>.const_add x
  have hfc : HasDerivAt (fun t => f (c t)) (fderiv ℝ f x v) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) x :=
      (hf x).hasFDerivAt
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (c 0) := by
      simpa [c] using hf'
    exact hf0.comp_hasDerivAt (0 : ℝ) hc
  have hsq := hfc.norm_sq
  have hconst : (fun t : ℝ => ‖f (c t)‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext t
    rw [hnorm]
    norm_num
  have hz : (2 : ℝ) * inner ℝ (f x) (fderiv ℝ f x v) = 0 := by
    have hzero : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const _ _
    rw [hconst] at hsq
    simpa [c] using hsq.unique hzero
  linarith

/-- The images of `d+1` vectors under the derivative of a norm-one map into
`EuclideanSpace ℝ (Fin (d+1))` are linearly dependent. -/
theorem not_linearIndependent_fderiv_of_norm_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} (hf : Differentiable ℝ f) (hnorm : ∀ x, ‖f x‖ = 1)
    (x : X) (v : Fin (d + 1) → X) :
¬LinearIndependent ℝ (fun i => fderiv ℝ f x (v i)) := by
  letI : Fact (Module.finrank ℝ E = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro hlin
  let S : Submodule ℝ E := Submodule.orthogonal (ℝ ∙ f x)
  let w : Fin (d + 1) → S := fun i =>
    ⟨fderiv ℝ f x (v i), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact inner_fderiv_eq_zero_of_norm_one hf hnorm x (v i)⟩
  have hw : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp S.subtype
    have hcoe : (S.subtype ∘ w) =
        (fun i => fderiv ℝ f x (v i)) := by
      rfl
    rw [hcoe]
    exact hlin
  have hcard := hw.fintype_card_le_finrank
  have hfx : f x ≠ 0 := by
    intro hx
    have := hnorm x
    rw [hx, norm_zero] at this
    norm_num at this
  have hdim : Module.finrank ℝ S = d := by
    simpa only [S] using
      (Submodule.finrank_orthogonal_span_singleton (n := d) hfx)
  rw [Fintype.card_fin, hdim] at hcard
  omega

/-- Consequently, every ambient `(d+1)`-form vanishes after composition with
the derivative of a sphere-valued map. -/
theorem alternating_comp_fderiv_eq_zero_of_norm_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} (hf : Differentiable ℝ f) (hnorm : ∀ x, ‖f x‖ = 1)
    (eta : E [⋀^Fin (d + 1)]→L[ℝ] ℝ) (x : X) :
    eta.compContinuousLinearMap (fderiv ℝ f x) = 0 := by
  ext v
  change eta (fun i => fderiv ℝ f x (v i)) = 0
  exact eta.toAlternatingMap.map_linearDependent _
    (not_linearIndependent_fderiv_of_norm_one hf hnorm x v)

/-- Pulling back any differentiable ambient `d`-form along a smooth norm-one
map gives a closed form. -/
theorem extDeriv_pullbackForm_eq_zero_of_norm_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {omega : E → E [⋀^Fin d]→L[ℝ] ℝ} {f : X → E}
    (homega : Differentiable ℝ omega) (hf : ContDiff ℝ ∞ f)
    (hnorm : ∀ x, ‖f x‖ = 1) :
    extDeriv (pullbackForm omega f) = 0 := by
  funext x
  change extDeriv
    (fun y => (omega (f y)).compContinuousLinearMap (fderiv ℝ f y)) x = 0
  rw [extDeriv_pullback (r := (2 : WithTop ℕ∞)) (homega (f x))
    (hf.contDiffAt.of_le (by
      exact WithTop.coe_le_coe.mpr le_top)) (by simp)]
  exact alternating_comp_fderiv_eq_zero_of_norm_one (hf.differentiable (by simp)) hnorm
    (extDeriv omega (f x)) x

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
