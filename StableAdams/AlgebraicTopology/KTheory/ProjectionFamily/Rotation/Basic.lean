module

public import StableAdams.Analysis.Matrix.Projection.PartialIsometryRotation
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Reindex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A continuous projection rotation from a rectangular partial isometry

The cosine and sine coefficients turn the algebraic rotation column into a
continuous family of finite complex star projections over a cylinder.  An
isomorphism between projection families supplies the rectangular implementer.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped ComplexOrder Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- First complex rotation coefficient on the unit interval. -/
def rotationCos (t : unitInterval) : ℂ :=
  (Real.cos (Real.pi / 2 * t.1) : ℂ)

/-- Second complex rotation coefficient on the unit interval. -/
def rotationSin (t : unitInterval) : ℂ :=
  (Real.sin (Real.pi / 2 * t.1) : ℂ)

private theorem continuous_rotationAngle :
    Continuous (fun t : unitInterval => Real.pi / 2 * t.1) :=
  continuous_const.mul continuous_subtype_val

theorem continuous_rotationCos : Continuous rotationCos :=
  Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp continuous_rotationAngle)

theorem continuous_rotationSin : Continuous rotationSin :=
  Complex.continuous_ofReal.comp
    (Real.continuous_sin.comp continuous_rotationAngle)

theorem star_rotationCos (t : unitInterval) : star (rotationCos t) = rotationCos t := by
  simpa only [rotationCos, Complex.star_def] using
    Complex.conj_ofReal (Real.cos (Real.pi / 2 * t.1))

theorem star_rotationSin (t : unitInterval) : star (rotationSin t) = rotationSin t := by
  simpa only [rotationSin, Complex.star_def] using
    Complex.conj_ofReal (Real.sin (Real.pi / 2 * t.1))

theorem rotationCos_mul_self_add_rotationSin_mul_self (t : unitInterval) :
    rotationCos t * rotationCos t + rotationSin t * rotationSin t = 1 := by
  have hreal := Real.cos_sq_add_sin_sq (Real.pi / 2 * t.1)
  have hcomplex :
      ((Real.cos (Real.pi / 2 * t.1) : ℝ) : ℂ) ^ 2 +
      ((Real.sin (Real.pi / 2 * t.1) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hreal
  simpa only [rotationCos, rotationSin, pow_two] using hcomplex

/-- The rectangular rotation column varies continuously in space and time. -/
theorem continuous_rotationColumn_of_projectionIso
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) :
    Continuous (fun z : X × unitInterval =>
      rotationColumn (rotationCos z.2) (rotationSin z.2)
        (p z.1) (e.hom z.1)) := by
  have hc : Continuous (fun z : X × unitInterval => rotationCos z.2) :=
    continuous_rotationCos.comp continuous_snd
  have hs : Continuous (fun z : X × unitInterval => rotationSin z.2) :=
    continuous_rotationSin.comp continuous_snd
  have hp : Continuous (fun z : X × unitInterval => p z.1) :=
    p.continuous.comp continuous_fst
  have hv : Continuous (fun z : X × unitInterval => e.hom z.1) :=
    e.continuous_hom.comp continuous_fst
  refine continuous_matrix fun i j => ?_
  cases i with
  | inl i =>
      change Continuous (fun z : X × unitInterval => rotationCos z.2 * p z.1 i j)
      exact hc.mul (hp.matrix_elem i j)
  | inr i =>
      change Continuous (fun z : X × unitInterval => rotationSin z.2 * e.hom z.1 i j)
      exact hs.mul (hv.matrix_elem i j)

/-- The actual cylinder family of star projections on the sum index set. -/
def rotationSumFamily
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) :
    ProjectionFamily (X × unitInterval) (Fin m ⊕ Fin n) where
  toFun z :=
    let W := rotationColumn (rotationCos z.2) (rotationSin z.2)
      (p z.1) (e.hom z.1)
    W * Wᴴ
  continuous_toFun := by
    let W : X × unitInterval → Matrix (Fin m ⊕ Fin n) (Fin m) ℂ :=
      fun z => rotationColumn (rotationCos z.2) (rotationSin z.2)
        (p z.1) (e.hom z.1)
    have hW : Continuous W := continuous_rotationColumn_of_projectionIso e
    exact hW.matrix_mul hW.matrix_conjTranspose
  isProjection z := by
    exact isStarProjection_rotationColumn_mul_conjTranspose
      (rotationCos z.2) (rotationSin z.2) (p z.1) (e.hom z.1)
      (p.isStarProjection z.1) (e.adjoint_mul z.1)
      (star_rotationCos z.2) (star_rotationSin z.2)
      (rotationCos_mul_self_add_rotationSin_mul_self z.2)

/-- Relabel the rotation to the finite-matrix index used by projection-cycle
K₀. -/
def rotationFamily
    {p : ProjectionFamily X (Fin m)} {q : ProjectionFamily X (Fin n)}
    (e : ProjectionIso p q) :
    ProjectionFamily (X × unitInterval) (Fin (m + n)) :=
  ProjectionFamily.reindex (rotationSumFamily e) finSumFinEquiv.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
