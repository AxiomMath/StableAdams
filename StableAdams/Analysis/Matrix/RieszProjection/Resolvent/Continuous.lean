module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Continuous contour resolvent for a finite parametric pencil

The normalized pencil `1 + (z - 1) A(x)` is evaluated on the fixed unit
circle. Pointwise invertibility on that boundary gives a continuous inverse
family. Integrating its finite matrix entries around the circle is therefore
continuous in `x`. This is the analytic input for a finite spectral index.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

variable (X : Type*) [TopologicalSpace X]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The normalized matrix pencil along the angular parametrization of the
unit circle. -/
def angularPencil (A : C(X, Matrix κ κ ℂ)) :
    C(X × ℝ, Matrix κ κ ℂ) :=
  ⟨fun p => 1 + (circleMap 0 1 p.2 - 1) • A p.1,
    continuous_const.add
      ((((continuous_circleMap 0 1).comp continuous_snd).sub continuous_const).smul
        (A.continuous.comp continuous_fst))⟩

private theorem angularPencil_isUnit
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1))
    (p : X × ℝ) : IsUnit (angularPencil X A p) := by
  let z : Circle := ⟨circleMap 0 1 p.2,
    circleMap_mem_sphere 0 (by norm_num) p.2⟩
  exact h (p.1, z)

/-- The inverse of a normalized pencil is a continuous matrix family on
parameter space times angle. -/
def angularPencilInverse
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    C(X × ℝ, Matrix κ κ ℂ) := by
  let F := angularPencil X A
  have hF : ∀ p : X × ℝ, IsUnit (F p) := angularPencil_isUnit X A h
  have hc : Continuous (fun p : X × ℝ => (F p)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hdet : (F p).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (hF p)).ne_zero
    have hci : ContinuousAt Ring.inverse (F p).det := by
      simpa only [Ring.inverse_eq_inv'] using
        (NormedField.continuousAt_inv.mpr hdet)
    exact (continuousAt_matrix_inv (F p) hci).comp F.continuous.continuousAt
  exact ⟨fun p => (F p)⁻¹, hc⟩

/-- Angular integrand of the normalized matrix resolvent. -/
def angularPencilIntegrand
    (A : C(X, Matrix κ κ ℂ))
    (h : ∀ p : X × Circle, IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    C(X × ℝ, Matrix κ κ ℂ) := by
  have hs : Continuous (fun p : X × ℝ => circleMap 0 1 p.2 * Complex.I) :=
    ((continuous_circleMap 0 1).comp continuous_snd).mul continuous_const
  have hm : Continuous (fun p : X × ℝ =>
      angularPencilInverse X A h p * A p.1) :=
    (angularPencilInverse X A h).continuous.mul
      (A.continuous.comp continuous_fst)
  exact ⟨fun p => (circleMap 0 1 p.2 * Complex.I) •
      (angularPencilInverse X A h p * A p.1), hs.smul hm⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
