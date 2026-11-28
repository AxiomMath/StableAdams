module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.Product
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.ProjectionUnitaryLoop
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchorLoopK0
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.ZeroAndTrivialFamily
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Parametric scalar monomials and the chosen Bott class

The scalar power loop is defined by repeated pointwise multiplication of the
genuine positive projection loop for a full finite family. The stable-swap
product law and the source-bound Bott anchor equation compute its actual
adjointed clutch class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition
open scoped Matrix

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {n : ℕ}

/-- The positive scalar circle monomial in every finite rank. -/
def parametricScalarOneLoop : C(X × CircleOne, UnitaryMatrices n) :=
  positiveProjectionUnitaryLoop (fullFamily X n)

/-- Repeated scalar monomial multiplication, with the identity normalized
using the positive loop of the zero projection. -/
def parametricScalarPowerLoop (r : ℕ) :
    C(X × CircleOne, UnitaryMatrices n) :=
  Nat.rec (positiveProjectionUnitaryLoop (ProjectionFamily.zero X (Fin n)))
    (fun _ U => parametricUnitaryProductLoop parametricScalarOneLoop U) r

omit [LocallyCompactSpace X] in
@[simp] theorem parametricScalarPowerLoop_zero :
    parametricScalarPowerLoop (X := X) (n := n) 0 =
      positiveProjectionUnitaryLoop (ProjectionFamily.zero X (Fin n)) := rfl

omit [LocallyCompactSpace X] in
@[simp] theorem parametricScalarPowerLoop_succ (r : ℕ) :
    parametricScalarPowerLoop (X := X) (n := n) (r + 1) =
      parametricUnitaryProductLoop parametricScalarOneLoop
        (parametricScalarPowerLoop r) := rfl

omit [LocallyCompactSpace X] in
/-- The first scalar monomial is the actual complex circle coordinate times
an identity matrix. -/
theorem parametricScalarOneLoop_apply (p : X × CircleOne) :
    (parametricScalarOneLoop (n := n) p).1 =
      (((complexCircleToCircleOne.symm p.2 : Circle) : ℂ)) •
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [parametricScalarOneLoop, positiveProjectionUnitaryLoop_apply,
    fullFamily_apply]
  simp

/-- The recursive loop is literally the scalar matrix with circle power r. -/
theorem parametricScalarPowerLoop_apply (r : ℕ) (p : X × CircleOne) :
    (parametricScalarPowerLoop (X := X) (n := n) r p).1 =
      (((complexCircleToCircleOne.symm p.2 : Circle) : ℂ) ^ r) •
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
  induction r with
  | zero =>
      rw [parametricScalarPowerLoop_zero, positiveProjectionUnitaryLoop_apply]
      change (((complexCircleToCircleOne.symm p.2 : Circle) : ℂ) •
        (0 : Matrix (Fin n) (Fin n) ℂ) + (1 - 0)) = _
      simp
  | succ r ih =>
      rw [parametricScalarPowerLoop_succ, parametricUnitaryProductLoop_apply,
        parametricScalarOneLoop_apply, ih]
      simp only [pow_succ, smul_mul_smul, Matrix.one_mul]
      rw [mul_comm]

variable [CompactSpace X]

/-- The reduced genuine adjointed clutch class of a scalar power is its
natural exponent times external multiplication of the full rank class by the
literal reduced Bott projection. -/
theorem parametricScalarPowerLoop_reducedKZero (r : ℕ) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (parametricScalarPowerLoop (X := X) (n := n) r))).toKZero -
          (fullFamily (X × SphereTwo) n).toKZero =
      r • bottExternalTransform X (fullFamily X n).toKZero := by
  induction r with
  | zero =>
      rw [parametricScalarPowerLoop_zero,
        positiveProjectionUnitaryLoop_reducedKZero]
      rw [zeroProjectionFamily_toKZero]
      simp
  | succ r ih =>
      rw [parametricScalarPowerLoop_succ,
        parametricLoopSphereProjection_adjoint_product_reducedKZero]
      change (parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop
            (positiveProjectionUnitaryLoop (fullFamily X n)))).toKZero -
            (fullFamily (X × SphereTwo) n).toKZero +
        ((parametricLoopSphereProjection
          (parametricUnitaryAdjointLoop (parametricScalarPowerLoop r))).toKZero -
            (fullFamily (X × SphereTwo) n).toKZero) = _
      rw [positiveProjectionUnitaryLoop_reducedKZero, ih]
      simp only [Nat.succ_eq_add_one, add_smul, one_smul]
      abel

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
