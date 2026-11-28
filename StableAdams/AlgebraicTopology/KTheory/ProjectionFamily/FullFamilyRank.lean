module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.FullFamily
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.PointRank
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank of full trivial projection families

A projection-cycle class whose reduced part vanishes at a point is the class
of a full trivial finite projection of the same pointwise rank. The result
uses the checked scalar K₀ classification and does not assume Bott periodicity.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open scoped Matrix
open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X]

/-- Pointwise rank of a family agrees with the scalar K₀ rank augmentation. -/
theorem projectionFamily_pointRank {m : ℕ}
    (p : ProjectionFamily X (Fin m)) (x : X) :
    KZeroSpace.pointRank x p.toKZero = (p x).rank := by
  change KZeroSpace.pointRank x (KZero.mk p.toCycle) = _
  rw [KZeroSpace.pointRank_mk]
  change ((matrixEval x p.toMatrixSection).rank : ℤ) = ((p x).rank : ℤ)
  rw [ProjectionFamily.matrixEval_toMatrixSection]

/-- The full projection family has rank equal to its matrix size. -/
theorem fullFamily_pointRank (n : ℕ) (x : X) :
    KZeroSpace.pointRank x (fullFamily X n).toKZero = (n : ℤ) := by
  rw [projectionFamily_pointRank, fullFamily_apply, Matrix.rank_one]
  simp

/-- The K₀ class of a full projection family is constant on the space. -/
theorem fullFamily_toKZero_eq_constant (n : ℕ) (x : X) :
    (fullFamily X n).toKZero =
      KZeroSpace.constant X (KZeroSpace.pointEval x (fullFamily X n).toKZero) := by
  let c : C(X, X) := ContinuousMap.const X x
  have h := congrArg ProjectionFamily.toKZero (fullFamily_pullback c n)
  rw [ProjectionFamily.toKZero_pullback, KZeroSpace.map_const] at h
  exact h.symm

/-- If one finite projection class has zero reduced part, it equals a full
trivial projection class with its pointwise rank. -/
theorem projectionFamily_toKZero_eq_full_of_reducedPart_eq_zero {m : ℕ}
    (p : ProjectionFamily X (Fin m)) (x : X)
    (h : KZeroSpace.reducedPart x p.toKZero = 0) :
    p.toKZero = (fullFamily X (p x).rank).toKZero := by
  have hv := congrArg Subtype.val h
  change p.toKZero -
    KZeroSpace.constant X (KZeroSpace.pointEval x p.toKZero) = 0 at hv
  have hp : p.toKZero =
      KZeroSpace.constant X (KZeroSpace.pointEval x p.toKZero) :=
    sub_eq_zero.mp hv
  have heval : KZeroSpace.pointEval x p.toKZero =
      KZeroSpace.pointEval x (fullFamily X (p x).rank).toKZero := by
    apply scalarKZeroEquivInt.injective
    change KZeroSpace.pointRank x p.toKZero =
      KZeroSpace.pointRank x (fullFamily X (p x).rank).toKZero
    rw [projectionFamily_pointRank, fullFamily_pointRank]
  calc
    p.toKZero =
        KZeroSpace.constant X (KZeroSpace.pointEval x p.toKZero) := hp
    _ = KZeroSpace.constant X
          (KZeroSpace.pointEval x (fullFamily X (p x).rank).toKZero) :=
      congrArg (KZeroSpace.constant X) heval
    _ = (fullFamily X (p x).rank).toKZero :=
      (fullFamily_toKZero_eq_constant (p x).rank x).symm

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
