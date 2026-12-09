module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.FullStabilizer
public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.ProjectionFamilyTensor
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.BottClass.ComplementSum
import StableAdams.AlgebraicTopology.KTheory.BottClass.SquareZero
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# K₀ of tensor powers of the actual Bott line

The checked square-zero calculation turns torsion of the reduced Bott class
into triviality of a tensor power of the actual Bott projection.  This is a
rank-one stabilization problem for a projection of ambient size `2^k`.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

private theorem one_add_pow_of_sq_zero {R : Type*} [CommRing R]
    (b : R) (hb : b * b = 0) (k : ℕ) :
    (1 + b) ^ k = 1 + k • b := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hmul : (k • b) * b = 0 := by
        rw [nsmul_eq_mul, mul_assoc, hb, mul_zero]
      rw [pow_succ, ih, succ_nsmul]
      calc
        (1 + k • b) * (1 + b) = 1 + (k • b) + b + (k • b) * b := by ring
        _ = 1 + ((k • b) + b) := by rw [hmul]; ring

/-- In the genuine commutative projection-cycle K₀ ring, vanishing of a
natural multiple of the reduced Bott class forces the actual Bott line
class to have that tensor power equal to the unit. -/
theorem bottKZero_pow_eq_one_of_reduced_nsmul_eq_zero
    (k : ℕ) (hzero : k • bottReducedKZero bottNorth = 0) :
    bottKZero ^ k = (1 : KZeroSpace SphereTwo) := by
  let b : KZeroSpace SphereTwo := bottKZero - 1
  have hb : b * b = 0 := bottKZero_sub_unit_square_zero
  have hval := congrArg Subtype.val hzero
  have hbn : k • b = 0 := by
    change k • (bottKZero - KZeroSpace.constant SphereTwo
      (KZeroSpace.pointEval bottNorth bottKZero)) = 0 at hval
    rw [pointEval_bottKZero_north, constant_unitClass_eq_trivialLine,
      trivialLine_toKZero_eq_unit] at hval
    exact hval
  have hdecomp : bottKZero = 1 + b := by
    dsimp [b]
    abel
  calc
    bottKZero ^ k = (1 + b) ^ k := by rw [hdecomp]
    _ = 1 + k • b := one_add_pow_of_sq_zero b hb k
    _ = 1 := by rw [hbn, add_zero]

/-- The `k`-fold tensor power of the literal Bott projection family.
Its ambient matrix size is carried by the dependent pair. -/
noncomputable def bottTensorPower :
    (k : ℕ) → Σ m : ℕ, ProjectionFamily SphereTwo (Fin m)
  | 0 => ⟨1, ProjectionFamily.trivial SphereTwo (Fin 1)⟩
  | k + 1 =>
      let q := bottTensorPower k
      ⟨2 * q.1, bottProjection.tensor q.2⟩

/-- The actual projection family represents the multiplicative K₀ power
of the original Bott class. -/
theorem bottTensorPower_class (k : ℕ) :
    (bottTensorPower k).2.toKZero = bottKZero ^ k := by
  induction k with
  | zero =>
      change (ProjectionFamily.trivial SphereTwo (Fin 1)).toKZero =
        (1 : KZeroSpace SphereTwo)
      exact trivialLine_toKZero_eq_unit
  | succ k ih =>
      change (bottProjection.tensor (bottTensorPower k).2).toKZero =
        bottKZero ^ (k + 1)
      rw [ProjectionFamily.toKZero_tensor, ih, pow_succ']
      rfl

/-- Genuine torsion of the reduced Bott class yields one full-stabilized
rectangular equivalence between the rank-one tensor power and the constant
line. -/
theorem exists_full_stabilizer_of_bottReduced_nsmul_eq_zero
    (k : ℕ) (hzero : k • bottReducedKZero bottNorth = 0) :
    ∃ n : ℕ, KTheory.Cycle.RectMvN
      ((bottTensorPower k).2.toCycle + KTheory.Cycle.full (X := SphereTwo) n)
      ((ProjectionFamily.trivial SphereTwo (Fin 1)).toCycle +
        KTheory.Cycle.full (X := SphereTwo) n) := by
  apply (KZero.mk_eq_iff_exists_full_rectMvN
    (bottTensorPower k).2.toCycle
    (ProjectionFamily.trivial SphereTwo (Fin 1)).toCycle).mp
  change (bottTensorPower k).2.toKZero =
    (ProjectionFamily.trivial SphereTwo (Fin 1)).toKZero
  rw [bottTensorPower_class]
  exact (bottKZero_pow_eq_one_of_reduced_nsmul_eq_zero k hzero).trans
    trivialLine_toKZero_eq_unit.symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
