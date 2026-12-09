module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.TensorColumn
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.LineColumn
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.TensorPowerK0
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.NoSection
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A canonical raw column for every actual Bott tensor power

The column is the iterated tensor of the nonzero Hopf vector. Its Gram scalar
is a power of the squared radius, it lies in the corresponding projection
range, and complex scaling multiplies it by the exact integer power.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory
open scoped Matrix

/-- The raw tensor power of the Hopf line vector, with the same ambient size
as the actual `bottTensorPower` projection family. -/
noncomputable def bottTensorColumn :
    (k : ℕ) → PuncturedComplexTwo →
      Matrix (Fin (bottTensorPower k).1) (Fin 1) ℂ
  | 0, _ => !![1]
  | k + 1, u => tensorLineColumn (lineColumn u.1) (bottTensorColumn k u)

private theorem lineColumn_gram_real (u : Fin 2 → ℂ) :
    (lineColumn u)ᴴ * lineColumn u = !![(hopfRadSq u : ℂ)] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [lineColumn, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hopfRadSq, Complex.normSq_eq_conj_mul_self,
    Fin.sum_univ_succ]

/-- The tensor-power column has strictly positive squared norm away from the
origin, expressed as the exact power of the Hopf squared radius. -/
theorem bottTensorColumn_gram (k : ℕ) (u : PuncturedComplexTwo) :
    (bottTensorColumn k u)ᴴ * bottTensorColumn k u =
      !![((hopfRadSq u.1 : ℂ) ^ k)] := by
  induction k with
  | zero =>
      ext i j
      fin_cases i
      fin_cases j
      rw [Matrix.mul_apply]
      change (∑ j : Fin 1, (!![1] : Matrix (Fin 1) (Fin 1) ℂ)ᴴ 0 j *
        (!![1] : Matrix (Fin 1) (Fin 1) ℂ) j 0) = 1
      norm_num [Matrix.conjTranspose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  | succ k ih =>
      change (tensorLineColumn (lineColumn u.1) (bottTensorColumn k u))ᴴ *
          tensorLineColumn (lineColumn u.1) (bottTensorColumn k u) = _
      rw [tensorLineColumn_gram, lineColumn_gram_real, ih]
      ext i j
      fin_cases i
      fin_cases j
      simp [pow_succ, mul_comm]

/-- The Hopf vector lies in the range of the actual Bott projection. -/
theorem bottMatrix_fixes_rawColumn (u : PuncturedComplexTwo) :
    bottMatrix (hopfSphere u) * lineColumn u.1 = lineColumn u.1 := by
  have hr : (hopfRadSq u.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hopfRadSq_pos u.1 u.2).ne'
  have hcoeff : hopfCoeff u.1 u.1 = 1 := by
    simp [hopfCoeff, hopfInner_self, hr]
  have hvec : hopfOuter u.1 *ᵥ u.1 = u.1 := by
    rw [hopfOuter_mulVec, hcoeff]
    simp
  rw [bottMatrix_hopfSphere]
  ext i j
  fin_cases j
  simpa [lineColumn, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    congrFun hvec i

/-- The raw tensor column is fixed by the genuine fiberwise Bott tensor-power
projection. -/
theorem bottTensorPower_fixes_column (k : ℕ) (u : PuncturedComplexTwo) :
    (bottTensorPower k).2 (hopfSphere u) * bottTensorColumn k u =
      bottTensorColumn k u := by
  induction k with
  | zero =>
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) * !![1] = !![1]
      exact one_mul _
  | succ k ih =>
      change tensorMatrix (bottMatrix (hopfSphere u))
          ((bottTensorPower k).2 (hopfSphere u)) *
          tensorMatrix (lineColumn u.1) (bottTensorColumn k u) = _
      rw [tensorMatrix_mul, bottMatrix_fixes_rawColumn, ih]
      rfl

private theorem lineColumn_smul_raw (c : ℂ) (u : Fin 2 → ℂ) :
    lineColumn (c • u) = c • lineColumn u := by
  ext i j
  fin_cases j
  simp [lineColumn, Pi.smul_apply, smul_eq_mul]

/-- Complex scaling of the Hopf vector has weight `k` on the raw tensor
column. -/
theorem bottTensorColumn_scale (k : ℕ) (c : ℂ) (hc : c ≠ 0)
    (u : PuncturedComplexTwo) :
    bottTensorColumn k (hopfScale c hc u) = c ^ k • bottTensorColumn k u := by
  induction k with
  | zero =>
      change (!![1] : Matrix (Fin 1) (Fin 1) ℂ) = 1 • !![1]
      exact (one_smul ℂ (!![1] : Matrix (Fin 1) (Fin 1) ℂ)).symm
  | succ k ih =>
      change tensorLineColumn (lineColumn (c • u.1))
          (bottTensorColumn k (hopfScale c hc u)) =
        c ^ (k + 1) • tensorLineColumn (lineColumn u.1) (bottTensorColumn k u)
      rw [lineColumn_smul_raw, ih, tensorLineColumn_smul_left,
        tensorLineColumn_smul_right, smul_smul, pow_succ]
      congr 1
      ring

/-- The raw tensor column varies continuously on punctured Hopf space. -/
theorem continuous_bottTensorColumn (k : ℕ) :
    Continuous (bottTensorColumn k) := by
  induction k with
  | zero =>
      exact continuous_const
  | succ k ih =>
      have hbase : Continuous fun u : PuncturedComplexTwo => lineColumn u.1 := by
        refine continuous_matrix fun i j => ?_
        change Continuous fun u : PuncturedComplexTwo => u.1 i
        exact (continuous_apply i).comp continuous_subtype_val
      change Continuous fun u : PuncturedComplexTwo =>
        tensorLineColumn (lineColumn u.1) (bottTensorColumn k u)
      exact continuous_tensorMatrix hbase ih

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
