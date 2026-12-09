module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.ExternalProduct
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Product.ExternalProductNaturality

@[expose] public section

/-!
A bilinear internal product on the projection model `KZeroSpace X`,
constructed from Kronecker products of projection matrices. It is the
pointwise coefficient-ring multiplication pairing on `C(X, ℂ)`.
This does not calculate the ring of a mapping cone.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Multiplication in a commutative star semiring is a star pairing. -/
def multiplicationPairing (A : Type*) [CommSemiring A] [StarRing A] :
    StarPairing A A A where
  toFun := {
    toFun := fun a => {
      toFun := fun b => a * b
      map_zero' := mul_zero a
      map_add' := mul_add a
    }
    map_zero' := by
      ext b
      exact zero_mul b
    map_add' := by
      intro a b
      ext c
      exact add_mul a b c
  }
  map_mul' := by
    intro a a' b b'
    change (a * a') * (b * b') = (a * b) * (a' * b')
    ac_rfl
  map_star' := by
    intro a b
    change star a * star b = star (a * b)
    rw [star_mul, mul_comm]

@[simp]
theorem multiplicationPairing_apply (A : Type*) [CommSemiring A] [StarRing A]
    (a b : A) : (multiplicationPairing A).toFun a b = a * b := rfl

/-- The bilinear internal product on the continuous-projection model. -/
noncomputable def KZeroSpace.product (X : Type*) [TopologicalSpace X] :
    KZeroSpace X →+ KZeroSpace X →+ KZeroSpace X :=
  KZero.extProd (multiplicationPairing C(X, ℂ))

/-- The product of cycle classes is represented by the Kronecker product of
projection matrices, with pointwise multiplication of coefficients. -/
@[simp]
theorem KZeroSpace.product_mk {X : Type*} [TopologicalSpace X]
    (a b : Cycle C(X, ℂ)) :
    KZeroSpace.product X (KZero.mk a) (KZero.mk b) =
      KZero.mk (Cycle.extProd (multiplicationPairing C(X, ℂ)) a b) :=
  KZero.extProd_mk (multiplicationPairing C(X, ℂ)) a b

/-- Pullback preserves the bilinear product on the projection K₀ model. -/
theorem KZeroSpace.map_product {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (a b : KZeroSpace Y) :
    KZeroSpace.map f (KZeroSpace.product Y a b) =
      KZeroSpace.product X (KZeroSpace.map f a) (KZeroSpace.map f b) := by
  change KZero.map (pullbackCoeffHom f)
      (KZero.extProd (multiplicationPairing C(Y, ℂ)) a b) =
    KZero.extProd (multiplicationPairing C(X, ℂ))
      (KZero.map (pullbackCoeffHom f) a)
      (KZero.map (pullbackCoeffHom f) b)
  apply KZero.map_extProd
  intro x y
  change pullbackCoeffHom f (x * y) = pullbackCoeffHom f x * pullbackCoeffHom f y
  exact map_mul (pullbackCoeffHom f) x y

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
