module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.InternalProduct
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Complement
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.BottClass.ComplementSum
import StableAdams.AlgebraicTopology.KTheory.BottClass.TensorComplement
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.AlgebraicTopology.KTheory.K0.Product.RingLaws
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The square of the reduced Bott class

This is a calculation in the actual internal product on complex projection-cycle
K₀ of the exact two-sphere. It uses the explicit trivialization of the tensor
of the Bott line with its orthogonal complement and the complementary-sum
identity. It does not identify the full K-ring of a sphere or cone.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

/-- The Bott line times its complementary line is the rank-one unit class. -/
theorem bottKZero_product_complement :
    KZeroSpace.product SphereTwo bottKZero bottProjection.complement.toKZero =
      KZero.unitClass C(SphereTwo, ℂ) := by
  calc
    KZeroSpace.product SphereTwo bottKZero bottProjection.complement.toKZero =
        (bottProjection.tensor bottProjection.complement).toKZero :=
      (ProjectionFamily.toKZero_tensor bottProjection bottProjection.complement).symm
    _ = (ProjectionFamily.trivial SphereTwo (Fin 1)).toKZero :=
      bottTensorComplementIso.toKZero_eq
    _ = KZero.unitClass C(SphereTwo, ℂ) := trivialLine_toKZero_eq_unit

/-- The actual Bott projection class minus the rank-one unit has square zero. -/
theorem bottKZero_sub_unit_square_zero :
    KZeroSpace.product SphereTwo
      (bottKZero - KZero.unitClass C(SphereTwo, ℂ))
      (bottKZero - KZero.unitClass C(SphereTwo, ℂ)) = 0 := by
  let b : KZeroSpace SphereTwo := bottKZero
  let c : KZeroSpace SphereTwo := bottProjection.complement.toKZero
  let u : KZeroSpace SphereTwo := KZero.unitClass C(SphereTwo, ℂ)
  let μ := KZeroSpace.product SphereTwo
  have hsum : b + c = u + u :=
    bottKZero_add_complement.trans trivialTwo_toKZero_eq_two_unit
  have hbc : μ b c = u := bottKZero_product_complement
  have hbu : μ b u = b := KZeroSpace.product_unitClass_right SphereTwo b
  have hub : μ u b = b := KZeroSpace.product_unitClass_left SphereTwo b
  have huu : μ u u = u := KZeroSpace.product_unitClass_left SphereTwo u
  have hbb : μ b b + u = b + b := by
    calc
      μ b b + u = μ b b + μ b c := by rw [hbc]
      _ = μ b (b + c) := (map_add (μ b) b c).symm
      _ = μ b (u + u) := congrArg (μ b) hsum
      _ = b + b := by simp only [map_add, hbu]
  have hleft (x : KZeroSpace SphereTwo) :
      μ (b - u) x = μ b x - μ u x := by
    simp only [map_sub, AddMonoidHom.sub_apply]
  have hright (x : KZeroSpace SphereTwo) :
      μ x (b - u) = μ x b - μ x u := by
    exact map_sub (μ x) b u
  change μ (b - u) (b - u) = 0
  calc
    μ (b - u) (b - u) =
        (μ b b - μ b u) - (μ u b - μ u u) := by
      rw [hleft, hright, hright]
    _ = μ b b + u - b - b := by rw [hbu, hub, huu]; abel
    _ = 0 := by
      calc
        μ b b + u - b - b = (μ b b + u) - (b + b) := by abel
        _ = 0 := sub_eq_zero.mpr hbb

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
