module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.Laurent
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.LoopIndex.ElementaryLoop.Index
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.ZeroAndTrivialFamily
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Identity normalization for the genuine matrix-loop spectral index

The elementary projection loop at the zero projection is literally the
constant identity loop. Its checked spectral-index calculation therefore
normalizes the homotopy-invariant index at the identity.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator unitInterval

variable (X : Type) [TopologicalSpace X]
variable (n : ℕ)

local instance identityMatrixLoopTopology :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℂ) :=
  (Matrix.linftyOpNormedRing : NormedRing
    (Matrix (Fin n) (Fin n) ℂ)).toUniformSpace.toTopologicalSpace

/-- The constant identity matrix loop of finite size. -/
def identityMatrixLoop : C(X × Circle, Matrix (Fin n) (Fin n) ℂ) :=
  ContinuousMap.const _ 1

theorem identityMatrixLoop_unit (p : X × Circle) :
    IsUnit (identityMatrixLoop X n p) := by
  change IsUnit (1 : Matrix (Fin n) (Fin n) ℂ)
  exact isUnit_one

/-- The zero-projection elementary Laurent loop is exactly the identity. -/
theorem elementaryZeroLoop_eq_identity :
    matrixLaurentEval X
      (elementaryProjectionLaurentCoefficients X
        (ProjectionFamily.zero X (Fin n))) = identityMatrixLoop X n := by
  apply ContinuousMap.ext
  intro p
  rw [elementaryProjectionLaurentCoefficients_eval]
  change (p.2 : ℂ)⁻¹ • (0 : Matrix (Fin n) (Fin n) ℂ) +
    (1 - 0) = (1 : Matrix (Fin n) (Fin n) ℂ)
  simp

variable [T35Space X] [CompactSpace X]

private theorem matrixLoopSpectralIndex_congr
    (F G : C(X × Circle, Matrix (Fin n) (Fin n) ℂ))
    (hF : ∀ p, IsUnit (F p)) (hG : ∀ p, IsUnit (G p))
    (h : F = G) :
    matrixLoopSpectralIndex X F hF = matrixLoopSpectralIndex X G hG := by
  cases h
  rfl

/-- The genuine corrected finite spectral index of the constant identity
matrix loop is zero in the actual projection-cycle K₀ group. -/
theorem matrixLoopSpectralIndex_identity_zero :
    matrixLoopSpectralIndex X (identityMatrixLoop X n)
      (identityMatrixLoop_unit X n) = 0 := by
  calc
    matrixLoopSpectralIndex X (identityMatrixLoop X n)
        (identityMatrixLoop_unit X n) =
      matrixLoopSpectralIndex X
        (matrixLaurentEval X
          (elementaryProjectionLaurentCoefficients X
            (ProjectionFamily.zero X (Fin n))))
        (elementaryProjectionLaurentCoefficients_unit X
          (ProjectionFamily.zero X (Fin n))) :=
      matrixLoopSpectralIndex_congr X n _ _ _ _
        (elementaryZeroLoop_eq_identity X n).symm
    _ = (ProjectionFamily.zero X (Fin n)).toKZero :=
      elementaryProjectionLoop_spectralIndex X
        (ProjectionFamily.zero X (Fin n))
    _ = 0 := zeroProjectionFamily_toKZero X n

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
