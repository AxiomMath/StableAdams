module

public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity of finite-matrix polar normalization

The polar factor is continuous on any continuous family of invertible complex
matrices.  This uses continuity of the CFC square root on the nonnegative cone
and continuity of inversion at invertible matrices.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The polar unitary varies continuously over a continuous family of
invertible finite complex matrices. -/
theorem continuous_polarUnitary (T : X → Matrix (Fin n) (Fin n) ℂ)
    (hT : Continuous T) (hdet : ∀ x, IsUnit (T x).det) :
    Continuous (fun x => polarUnitary (T x)) := by
  have hG : Continuous (fun x : X => (T x)ᴴ * T x) :=
    hT.matrix_conjTranspose.matrix_mul hT
  have hS : Continuous (fun x : X => CFC.sqrt ((T x)ᴴ * T x)) := by
    exact (CFC.continuousOn_sqrt (A := Matrix (Fin n) (Fin n) ℂ)).comp_continuous hG
      (fun x => (Matrix.posSemidef_conjTranspose_mul_self (T x)).nonneg)
  have hSinv : Continuous (fun x : X => (CFC.sqrt ((T x)ᴴ * T x))⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hSdet : IsUnit (CFC.sqrt ((T x)ᴴ * T x)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (polarSqrt_isUnit (T x) (hdet x))
    have hInvAt : ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℂ => A⁻¹)
        (CFC.sqrt ((T x)ᴴ * T x)) :=
      continuousAt_matrix_inv _ (by
        simpa only [Ring.inverse_eq_inv'] using
          (NormedField.continuousAt_inv.mpr (isUnit_iff_ne_zero.mp hSdet)))
    have hcomp : ContinuousAt ((fun A : Matrix (Fin n) (Fin n) ℂ => A⁻¹) ∘
        (fun y : X => CFC.sqrt ((T y)ᴴ * T y))) x :=
      ContinuousAt.comp'
        (f := fun y : X => CFC.sqrt ((T y)ᴴ * T y))
        (g := fun A : Matrix (Fin n) (Fin n) ℂ => A⁻¹)
        hInvAt hS.continuousAt
    exact hcomp
  change Continuous (fun x => T x * (CFC.sqrt ((T x)ᴴ * T x))⁻¹)
  exact hT.matrix_mul hSinv

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
