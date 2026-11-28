module

public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.Space.PointRank

@[expose] public section

/-!
# Basepoint independence of projection-cycle reduced K₀ on a preconnected base

The scalar evaluation of a virtual projection cycle is its integer rank.
That rank is constant on a preconnected space, so every point gives the
same kernel in genuine reduced projection-cycle K₀.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

/-- K₀ evaluations at two points of a preconnected space agree. -/
theorem KZeroSpace.pointEval_eq_of_preconnected (x y : X) :
    KZeroSpace.pointEval x = KZeroSpace.pointEval y := by
  apply AddMonoidHom.ext
  intro a
  apply scalarKZeroEquivInt.injective
  exact KZeroSpace.pointRank_apply_eq_of_preconnected x y a

/-- On a preconnected space, changing the basepoint leaves genuine reduced
projection-cycle K₀ unchanged as an additive group. -/
def ReducedKZeroSpace.basepointEquiv (x y : X) :
    ReducedKZeroSpace X x ≃+ ReducedKZeroSpace X y where
  toFun a := ⟨a.1, by
    change KZeroSpace.pointEval y a.1 = 0
    rw [← KZeroSpace.pointEval_eq_of_preconnected x y]
    exact a.2⟩
  invFun b := ⟨b.1, by
    change KZeroSpace.pointEval x b.1 = 0
    rw [KZeroSpace.pointEval_eq_of_preconnected x y]
    exact b.2⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv b := by apply Subtype.ext; rfl
  map_add' a b := by apply Subtype.ext; rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
