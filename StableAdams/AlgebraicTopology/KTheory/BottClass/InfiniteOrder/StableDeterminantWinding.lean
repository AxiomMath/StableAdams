module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.StableMatrix
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.TensorPowerColumn
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.StableDeterminant
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.WindingObstruction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integer winding excludes torsion of the actual reduced Bott class

If a positive natural multiple of the reduced Bott class vanishes, the
square-zero identity turns the corresponding tensor power of the actual Bott
projection into the constant line in projection-cycle K₀. A full stabilized
rectangular implementer would yield a continuous nonzero determinant on
punctured Hopf coordinates with scaling degree equal to that multiple.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory
open scoped Matrix

/-- The square determinant induced by a stabilized equivalence of the actual
`k`-fold Bott tensor projection and the constant line. -/
noncomputable def bottTensorStableDet (k n : ℕ)
    (v : Matrix (Fin (1 + n)) (Fin ((bottTensorPower k).1 + n))
      C(SphereTwo, ℂ))
    (u : PuncturedComplexTwo) : ℂ :=
  (tensorStableRectMatrix (bottTensorPower k).1 n v (hopfSphere u) *
    tensorStabilizedColumn (n := n) (bottTensorColumn k u)).det

/-- The stabilized tensor determinant never vanishes on punctured Hopf
coordinates. -/
theorem bottTensorStableDet_ne_zero (k n : ℕ)
    (v : Matrix (Fin (1 + n)) (Fin ((bottTensorPower k).1 + n))
      C(SphereTwo, ℂ))
    (hv : vᴴ * v = ((bottTensorPower k).2.toCycle +
      Cycle.full (X := SphereTwo) n).proj)
    (u : PuncturedComplexTwo) :
    bottTensorStableDet k n v u ≠ 0 := by
  have hr : ((hopfRadSq u.1 : ℂ) ^ k) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hopfRadSq_pos u.1 u.2).ne')
  exact tensorStableDet_ne_zero
    ((bottTensorPower k).2 (hopfSphere u))
    (tensorStableRectMatrix (bottTensorPower k).1 n v (hopfSphere u))
    (bottTensorColumn k u) ((hopfRadSq u.1 : ℂ) ^ k) hr
    (tensorStableRectMatrix_gram (bottTensorPower k).2 n v hv (hopfSphere u))
    (bottTensorPower_fixes_column k u) (bottTensorColumn_gram k u)

/-- The stabilized tensor determinant varies continuously on punctured
Hopf space. -/
theorem continuous_bottTensorStableDet (k n : ℕ)
    (v : Matrix (Fin (1 + n)) (Fin ((bottTensorPower k).1 + n))
      C(SphereTwo, ℂ)) :
    Continuous (bottTensorStableDet k n v) := by
  change Continuous (fun u : PuncturedComplexTwo =>
    (tensorStableRectMatrix (bottTensorPower k).1 n v (hopfSphere u) *
      tensorStabilizedColumn (n := n) (bottTensorColumn k u)).det)
  exact (((continuous_tensorStableRectMatrix (bottTensorPower k).1 n v).comp
    continuous_hopfSphere).matrix_mul
      (continuous_tensorStabilizedColumn (n := n)
        (continuous_bottTensorColumn k))).matrix_det

/-- Scaling the Hopf vector by a nonzero complex number scales the determinant
by its `k`th power. -/
theorem bottTensorStableDet_scale (k n : ℕ)
    (v : Matrix (Fin (1 + n)) (Fin ((bottTensorPower k).1 + n))
      C(SphereTwo, ℂ))
    (c : ℂ) (hc : c ≠ 0) (u : PuncturedComplexTwo) :
    bottTensorStableDet k n v (hopfScale c hc u) =
      c ^ k * bottTensorStableDet k n v u := by
  change (tensorStableRectMatrix (bottTensorPower k).1 n v
      (hopfSphere (hopfScale c hc u)) *
    tensorStabilizedColumn (n := n)
      (bottTensorColumn k (hopfScale c hc u))).det =
      c ^ k * (tensorStableRectMatrix (bottTensorPower k).1 n v
        (hopfSphere u) * tensorStabilizedColumn (bottTensorColumn k u)).det
  rw [hopfSphere_scale c hc u, bottTensorColumn_scale]
  exact tensorStableDet_smul
    (tensorStableRectMatrix (bottTensorPower k).1 n v (hopfSphere u))
    (bottTensorColumn k u) (c ^ k)

/-- No positive Bott tensor power is full-stably equivalent to a constant
line projection. -/
theorem no_bottTensor_full_stabilizer (k : ℕ) (hk : 0 < k) :
    ¬ ∃ n : ℕ, Cycle.RectMvN
      ((bottTensorPower k).2.toCycle + Cycle.full (X := SphereTwo) n)
      ((ProjectionFamily.trivial SphereTwo (Fin 1)).toCycle +
        Cycle.full (X := SphereTwo) n) := by
  rintro ⟨n, v, hv, _⟩
  exact not_nonvanishing_hopfScale_degree k hk (bottTensorStableDet k n v)
    (continuous_bottTensorStableDet k n v)
    (bottTensorStableDet_ne_zero k n v hv)
    (fun c hc u => bottTensorStableDet_scale k n v c hc u)

/-- Every strictly positive natural multiple of the actual reduced Bott
class in projection-cycle K₀ is nonzero. -/
theorem bottReducedKZero_north_nsmul_ne_zero (k : ℕ) (hk : 0 < k) :
    k • bottReducedKZero bottNorth ≠ 0 := by
  intro hzero
  exact no_bottTensor_full_stabilizer k hk
    (exists_full_stabilizer_of_bottReduced_nsmul_eq_zero k hzero)

/-- The actual reduced Bott class has infinite additive order in the
projection-cycle reduced K₀ group. -/
theorem bottReducedKZero_north_addOrderOf_eq_zero :
    addOrderOf (bottReducedKZero bottNorth) = 0 := by
  apply addOrderOf_eq_zero_iff'.mpr
  intro k hk
  exact bottReducedKZero_north_nsmul_ne_zero k hk

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
