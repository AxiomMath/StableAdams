module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas

@[expose] public section

/-!
# Pointed reduced projection K₀

For a pointed space `(X, x)`, evaluation of continuous complex-valued
functions at `x` induces a map `KZeroSpace X →+ KZero ℂ`. The constant
functions split this map, so its kernel is a direct additive summand.

This is a genuine statement about the projection-cycle K₀ model. It does not
calculate the kernel for a sphere or mapping cone, nor supply Bott classes or
Adams operations.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Evaluation of continuous complex-valued functions at a point. -/
noncomputable def pointEvalCoeffHom {X : Type*} [TopologicalSpace X] (x : X) :
    C(X, ℂ) →⋆ₙ+* ℂ where
  toFun f := f x
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl

/-- Inclusion of scalars as constant functions. -/
noncomputable def constantCoeffHom (X : Type*) [TopologicalSpace X] :
    ℂ →⋆ₙ+* C(X, ℂ) where
  toFun z := ContinuousMap.const X z
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

/-- Evaluating a constant function returns its value. -/
theorem pointEvalCoeffHom_comp_constant {X : Type*} [TopologicalSpace X] (x : X) :
    (pointEvalCoeffHom x).comp (constantCoeffHom X) =
      NonUnitalStarRingHom.id ℂ := by
  ext z
  rfl

/-- Point evaluation on projection-cycle K₀. -/
noncomputable def KZeroSpace.pointEval {X : Type*} [TopologicalSpace X] (x : X) :
    KZeroSpace X →+ KZero ℂ :=
  KZero.map (pointEvalCoeffHom x)

/-- Constant K₀ classes on a space. -/
noncomputable def KZeroSpace.constant (X : Type*) [TopologicalSpace X] :
    KZero ℂ →+ KZeroSpace X :=
  KZero.map (constantCoeffHom X)

/-- Point evaluation is split by constant classes. -/
theorem KZeroSpace.pointEval_constant {X : Type*} [TopologicalSpace X] (x : X) :
    (KZeroSpace.pointEval x).comp (KZeroSpace.constant X) =
      AddMonoidHom.id (KZero ℂ) := by
  change (KZero.map (pointEvalCoeffHom x)).comp (KZero.map (constantCoeffHom X)) =
    AddMonoidHom.id (KZero ℂ)
  rw [← KZero.map_comp, pointEvalCoeffHom_comp_constant, KZero.map_id]

/-- The reduced projection-cycle K₀ group at a point is the kernel of
point evaluation. -/
noncomputable abbrev ReducedKZeroSpace (X : Type*) [TopologicalSpace X] (x : X) :
    AddSubgroup (KZeroSpace X) :=
  (KZeroSpace.pointEval x).ker

/-- Subtract the constant class carrying the value at the chosen point. -/
noncomputable def KZeroSpace.reducedPart {X : Type*} [TopologicalSpace X] (x : X) :
    KZeroSpace X →+ ReducedKZeroSpace X x where
  toFun a := ⟨a - KZeroSpace.constant X (KZeroSpace.pointEval x a), by
    change KZeroSpace.pointEval x
      (a - KZeroSpace.constant X (KZeroSpace.pointEval x a)) = 0
    rw [map_sub]
    have h := DFunLike.congr_fun (KZeroSpace.pointEval_constant x)
      (KZeroSpace.pointEval x a)
    change KZeroSpace.pointEval x
      (KZeroSpace.constant X (KZeroSpace.pointEval x a)) =
        KZeroSpace.pointEval x a at h
    rw [h, sub_self]⟩
  map_zero' := by
    ext
    simp
  map_add' a b := by
    apply Subtype.ext
    change (a + b) - KZeroSpace.constant X (KZeroSpace.pointEval x (a + b)) =
      (a - KZeroSpace.constant X (KZeroSpace.pointEval x a)) +
        (b - KZeroSpace.constant X (KZeroSpace.pointEval x b))
    simp only [map_add]
    abel

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
