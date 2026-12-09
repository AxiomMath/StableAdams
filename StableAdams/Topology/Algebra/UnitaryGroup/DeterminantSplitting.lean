module

public import StableAdams.Topology.Algebra.UnitaryGroup.DeterminantSection
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.LoopDifferenceExtension
public import StableAdams.Topology.Algebra.UnitaryGroup.SpecialUnitaryHomeomorph
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Determinant splitting for finite unitary matrices
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open scoped Matrix

/-- Finite-unitary determinant respects matrix multiplication. -/
theorem UnitaryMatrices.detCircle_mul {n : ℕ}
    (U V : UnitaryMatrices n) :
    (UnitaryMatrices.mul U V).detCircle = U.detCircle * V.detCircle := by
  apply Circle.ext
  change (U.1 * V.1).det = U.1.det * V.1.det
  exact Matrix.det_mul U.1 V.1

/-- Finite-unitary determinant sends adjoint to inverse. -/
theorem UnitaryMatrices.detCircle_adjoint {n : ℕ}
    (U : UnitaryMatrices n) :
    (UnitaryMatrices.adjoint U).detCircle = U.detCircle⁻¹ := by
  apply Circle.ext
  change U.1ᴴ.det = ((U.detCircle⁻¹ : Circle) : ℂ)
  rw [Matrix.det_conjTranspose, Circle.coe_inv_eq_conj]
  rfl

/-- The special-unitary remainder after removing the determinant with
the continuous diagonal section. -/
def unitaryDeterminantKernel (n : ℕ) (U : UnitaryMatrices (1 + n)) :
    DeterminantOneUnitaryMatrices (1 + n) := by
  refine ⟨UnitaryMatrices.difference (unitaryDiagonal n U.detCircle) U, ?_⟩
  change (UnitaryMatrices.mul (UnitaryMatrices.adjoint
    (unitaryDiagonal n U.detCircle)) U).detCircle = 1
  rw [UnitaryMatrices.detCircle_mul, UnitaryMatrices.detCircle_adjoint,
    unitaryDiagonal_detCircle]
  exact inv_mul_cancel U.detCircle

/-- The determinant-one remainder varies continuously with the original
unitary matrix. -/
theorem continuous_unitaryDeterminantKernel (n : ℕ) :
    Continuous (unitaryDeterminantKernel n) := by
  apply Continuous.subtype_mk
  have hd : Continuous (fun U : UnitaryMatrices (1 + n) =>
      unitaryDiagonal n U.detCircle) :=
    (continuous_unitaryDiagonal n).comp
      (UnitaryMatrices.continuous_detCircle (1 + n))
  apply Continuous.subtype_mk
  change Continuous (fun U : UnitaryMatrices (1 + n) =>
    (unitaryDiagonal n U.detCircle).1ᴴ * U.1)
  exact hd.subtype_val.matrix_conjTranspose.matrix_mul continuous_subtype_val

/-- Continuous-map version of the determinant-one remainder. -/
def unitaryDeterminantKernelMap (n : ℕ) :
    C(UnitaryMatrices (1 + n), DeterminantOneUnitaryMatrices (1 + n)) :=
  ⟨unitaryDeterminantKernel n, continuous_unitaryDeterminantKernel n⟩

/-- The special-unitary remainder of a literal equator unitary loop. -/
def unitaryLoopDeterminantKernel (n : ℕ)
    (U : C(CircleOne, UnitaryMatrices (1 + n))) :
    C(CircleOne, DeterminantOneUnitaryMatrices (1 + n)) :=
  (unitaryDeterminantKernelMap n).comp U

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
