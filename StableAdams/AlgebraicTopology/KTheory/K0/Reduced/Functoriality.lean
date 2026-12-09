module

public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas

@[expose] public section

/-!
# Functoriality of pointed reduced projection K₀

Pullback by a continuous map commutes with point evaluation. Thus it maps
reduced classes at the image of the basepoint to reduced classes at the
basepoint. No sphere or mapping-cone group is calculated here.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Coefficient pullback followed by evaluation is evaluation at the image. -/
theorem pointEvalCoeffHom_comp_pullback {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    (pointEvalCoeffHom x).comp (pullbackCoeffHom f) =
      pointEvalCoeffHom (f x) := by
  ext g
  rfl

/-- Projection-cycle K₀ pullback commutes with point evaluation. -/
theorem KZeroSpace.pointEval_map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) (a : KZeroSpace Y) :
    KZeroSpace.pointEval x (KZeroSpace.map f a) =
      KZeroSpace.pointEval (f x) a := by
  have h := DFunLike.congr_fun
    (KZero.map_comp (pointEvalCoeffHom x) (pullbackCoeffHom f)) a
  change KZero.map ((pointEvalCoeffHom x).comp (pullbackCoeffHom f)) a =
    KZero.map (pointEvalCoeffHom x) (KZero.map (pullbackCoeffHom f) a) at h
  rw [pointEvalCoeffHom_comp_pullback] at h
  exact h.symm

/-- Coefficient pullback along the identity is the identity. -/
theorem pullbackCoeffHom_id (X : Type*) [TopologicalSpace X] :
    pullbackCoeffHom (ContinuousMap.id X) =
      NonUnitalStarRingHom.id C(X, ℂ) := by
  ext g
  rfl

/-- Coefficient pullback reverses composition of continuous maps. -/
theorem pullbackCoeffHom_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    pullbackCoeffHom (g.comp f) =
      (pullbackCoeffHom f).comp (pullbackCoeffHom g) := by
  ext h
  rfl

/-- Projection-cycle K₀ pullback preserves the identity. -/
theorem KZeroSpace.map_id (X : Type*) [TopologicalSpace X] :
    KZeroSpace.map (ContinuousMap.id X) = AddMonoidHom.id (KZeroSpace X) := by
  change KZero.map (pullbackCoeffHom (ContinuousMap.id X)) =
    AddMonoidHom.id (KZeroSpace X)
  rw [pullbackCoeffHom_id, KZero.map_id]

/-- Projection-cycle K₀ pullback reverses composition. -/
theorem KZeroSpace.map_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    KZeroSpace.map (g.comp f) =
      (KZeroSpace.map f).comp (KZeroSpace.map g) := by
  change KZero.map (pullbackCoeffHom (g.comp f)) =
    (KZero.map (pullbackCoeffHom f)).comp (KZero.map (pullbackCoeffHom g))
  rw [pullbackCoeffHom_comp, KZero.map_comp]

/-- Pullback on pointed reduced projection-cycle K₀. -/
noncomputable def ReducedKZeroSpace.map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    ReducedKZeroSpace Y (f x) →+ ReducedKZeroSpace X x where
  toFun a := ⟨KZeroSpace.map f a.1, by
    change KZeroSpace.pointEval x (KZeroSpace.map f a.1) = 0
    rw [KZeroSpace.pointEval_map]
    exact a.2⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (KZeroSpace.map f)
  map_add' a b := by
    apply Subtype.ext
    exact map_add (KZeroSpace.map f) a.1 b.1

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
