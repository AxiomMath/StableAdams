module

public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.InternalProduct
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Product.ExternalProductNaturality

@[expose] public section

/-!
# Product and pointed reduced projection K₀

Point evaluation preserves the bilinear projection-cycle product. Hence the
reduced kernel is closed under multiplication by any projection K₀ class.
This does not identify a mapping-cone ring or calculate a cup square.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- The product on projection K₀ over the scalar coefficient ring. -/
noncomputable def KZero.scalarProduct : KZero ℂ →+ KZero ℂ →+ KZero ℂ :=
  KZero.extProd (multiplicationPairing ℂ)

/-- Evaluation at a point preserves the bilinear projection-cycle product. -/
theorem KZeroSpace.pointEval_product {X : Type*} [TopologicalSpace X] (x : X)
    (a b : KZeroSpace X) :
    KZeroSpace.pointEval x (KZeroSpace.product X a b) =
      KZero.scalarProduct (KZeroSpace.pointEval x a) (KZeroSpace.pointEval x b) := by
  change KZero.map (pointEvalCoeffHom x)
      (KZero.extProd (multiplicationPairing C(X, ℂ)) a b) =
    KZero.extProd (multiplicationPairing ℂ)
      (KZero.map (pointEvalCoeffHom x) a)
      (KZero.map (pointEvalCoeffHom x) b)
  apply KZero.map_extProd
  intro u v
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
