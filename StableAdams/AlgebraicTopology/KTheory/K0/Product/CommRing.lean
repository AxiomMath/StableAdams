module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.RingLaws
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The commutative ring of complex projection-cycle K₀ classes

The previously checked Kronecker product is a bilinear, associative,
commutative product with rank-one full projection as unit. This file installs
those laws as a standard ring instance on `KZeroSpace X`.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- The internal product gives the projection-cycle K₀ group of a space its
natural commutative ring structure. -/
noncomputable instance KZeroSpace.instCommRing (X : Type*) [TopologicalSpace X] :
    CommRing (KZeroSpace X) where
  mul a b := KZeroSpace.product X a b
  one := KZero.unitClass C(X, ℂ)
  mul_assoc a b c := KZeroSpace.product_assoc X a b c
  one_mul a := KZeroSpace.product_unitClass_left X a
  mul_one a := KZeroSpace.product_unitClass_right X a
  mul_comm a b := KZeroSpace.product_comm X a b
  left_distrib a b c := map_add (KZeroSpace.product X a) b c
  right_distrib a b c := by
    change KZeroSpace.product X (a + b) c =
      KZeroSpace.product X a c + KZeroSpace.product X b c
    have h := congrArg (fun f : KZeroSpace X →+ KZeroSpace X => f c)
      (map_add (KZeroSpace.product X) a b)
    simpa only [AddMonoidHom.add_apply] using h
  zero_mul a := by
    change KZeroSpace.product X 0 a = 0
    simp only [map_zero, AddMonoidHom.zero_apply]
  mul_zero a := by
    change KZeroSpace.product X a 0 = 0
    exact map_zero (KZeroSpace.product X a)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
