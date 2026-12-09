module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.EquatorTransition
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Polar normalization of an invertible finite loop homotopy

A jointly continuous path of invertible complex matrices yields a joint path
of full unitary loops by finite polar decomposition. The checked clutch
homotopy theorem then compares the genuine endpoint projection K₀ classes.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix.Norms.L2Operator

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

/-- Polar-normalize a continuous family of invertible finite complex matrices
into a continuous family of actual full unitary matrices. -/
def polarUnitaryMatrixFamily
    (A : C(Y, Matrix (Fin N) (Fin N) ℂ))
    (hA : ∀ y : Y, IsUnit (A y)) : C(Y, UnitaryMatrices N) := by
  have hdet : ∀ y : Y, IsUnit (A y).det :=
    fun y => (Matrix.isUnit_iff_isUnit_det _).mp (hA y)
  refine ⟨fun y => ⟨polarUnitary (A y),
    polarUnitary_conjTranspose_mul (A y) (hdet y),
    polarUnitary_mul_conjTranspose (A y) (hdet y)⟩, ?_⟩
  exact Continuous.subtype_mk
    (continuous_polarUnitary A A.continuous hdet) _

@[simp] theorem polarUnitaryMatrixFamily_apply
    (A : C(Y, Matrix (Fin N) (Fin N) ℂ))
    (hA : ∀ y : Y, IsUnit (A y)) (y : Y) :
    ((polarUnitaryMatrixFamily A hA y : UnitaryMatrices N) :
      Matrix (Fin N) (Fin N) ℂ) = polarUnitary (A y) := rfl

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
variable [CompactSpace X]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
