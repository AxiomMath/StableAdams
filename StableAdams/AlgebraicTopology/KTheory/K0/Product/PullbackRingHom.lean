module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ring-valued pullback on projection-cycle K₀

Pullback of complex projection cycles preserves the internal product and the
rank-one unit. Thus the existing additive map is a unital ring homomorphism.
Identity and composition are the existing projection-cycle functorial laws.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Continuous pullback as a ring homomorphism on the actual projection-cycle
K₀ rings. -/
noncomputable def KZeroSpace.ringMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    KZeroSpace Y →+* KZeroSpace X where
  toFun := KZeroSpace.map f
  map_one' := by
    change KZero.map (pullbackCoeffHom f) (KZero.unitClass C(Y, ℂ)) =
      KZero.unitClass C(X, ℂ)
    exact KZero.map_unitClass (pullbackCoeffHom f) (by ext x; rfl)
  map_mul' a b := by
    change KZeroSpace.map f (KZeroSpace.product Y a b) =
      KZeroSpace.product X (KZeroSpace.map f a) (KZeroSpace.map f b)
    exact KZeroSpace.map_product f a b
  map_zero' := map_zero (KZeroSpace.map f)
  map_add' a b := map_add (KZeroSpace.map f) a b

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
