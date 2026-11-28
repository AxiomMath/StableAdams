module

public import StableAdams.AlgebraicTopology.KTheory.K0.Point.EquivInt
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.MatrixSection
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rank

@[expose] public section

/-!
# Pointwise integral rank of projection-cycle K₀

Scalar K₀ evaluation followed by the checked `KZero ℂ ≃+ ℤ` equivalence
defines an integer-rank homomorphism at every point. On a preconnected space
these homomorphisms agree, because every continuous finite complex projection
family has constant matrix rank.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- Integer rank of a projection-cycle K₀ class at a point. -/
noncomputable def KZeroSpace.pointRank {X : Type*} [TopologicalSpace X] (x : X) :
    KZeroSpace X →+ ℤ :=
  scalarKZeroEquivInt.toAddMonoidHom.comp (KZeroSpace.pointEval x)

/-- On a cycle, point rank is the rank of its evaluated scalar matrix. -/
theorem KZeroSpace.pointRank_mk {X : Type*} [TopologicalSpace X]
    (x : X) (c : Cycle C(X, ℂ)) :
    KZeroSpace.pointRank x (KZero.mk c) =
      (StableAdams.SphereKTheory.ComplexTopologicalKTheory.matrixEval x c.proj).rank := by
  change scalarKZeroEquivInt
    (KZero.map (pointEvalCoeffHom x) (KZero.mk c)) = _
  rw [KZero.map_mk, scalarKZeroEquivInt_mk]
  rfl

/-- On a preconnected base, integer rank is independent of the chosen point. -/
theorem KZeroSpace.pointRank_eq_of_preconnected {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (x y : X) :
    KZeroSpace.pointRank x = KZeroSpace.pointRank y := by
  apply KZero.hom_ext
  intro c
  rw [KZeroSpace.pointRank_mk, KZeroSpace.pointRank_mk]
  have h := ProjectionFamily.rank_eq_of_preconnected
    (ProjectionFamily.ofMatrixSection c.proj c.isProj) x y
  exact congrArg (fun r : ℕ => (r : ℤ)) h

/-- The rank of any K₀ class on a preconnected base agrees at all points. -/
theorem KZeroSpace.pointRank_apply_eq_of_preconnected {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (x y : X) (a : KZeroSpace X) :
    KZeroSpace.pointRank x a = KZeroSpace.pointRank y a := by
  exact DFunLike.congr_fun (KZeroSpace.pointRank_eq_of_preconnected x y) a

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
