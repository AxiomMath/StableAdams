module

public import StableAdams.AlgebraicTopology.KTheory.K0.Product.InternalProduct
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
Fiberwise Kronecker products of continuous projection families represent the
bilinear product in the projection K₀ model. This remains a projection-model
statement, with no comparison to another bundle K-theory.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open Matrix KTheory

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

namespace ProjectionFamily

/-- Fiberwise tensor product of two continuous complex projection families. -/
noncomputable def tensor (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n)) : ProjectionFamily X (Fin (m * n)) where
  toFun x := kron (multiplicationPairing ℂ) (p x) (q x)
  continuous_toFun := by
    refine continuous_matrix fun i j => ?_
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hc := (p.continuous.matrix_elem i₁ j₁).mul
      (q.continuous.matrix_elem i₂ j₂)
    convert hc using 1
    funext x
    simp [kron_apply, multiplicationPairing_apply]
  isProjection x := isStarProjection_kron (multiplicationPairing ℂ)
    (p.isStarProjection x) (q.isStarProjection x)

/-- K₀ multiplication agrees with fiberwise tensoring of projection
families. -/
theorem toKZero_tensor (p : ProjectionFamily X (Fin m))
    (q : ProjectionFamily X (Fin n)) :
    (p.tensor q).toKZero = KZeroSpace.product X p.toKZero q.toKZero := by
  change KZero.mk (p.tensor q).toCycle =
    KZeroSpace.product X (KZero.mk p.toCycle) (KZero.mk q.toCycle)
  rw [KZeroSpace.product_mk]
  congr 1

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
