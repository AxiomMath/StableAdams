module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.Projection
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A Bott projection family on the exact two-sphere

This packages the explicit Hermitian idempotent as a continuous family of
finite complex projections and defines its projection-cycle K₀ class and
pointed reduced part. Nontriviality and the Bott generator theorem remain open.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

/-- The standard Bott projection family on `S²`. -/
noncomputable def bottProjection : ProjectionFamily SphereTwo (Fin 2) where
  toFun := bottMatrix
  continuous_toFun := continuous_bottMatrix
  isProjection := bottMatrix_isStarProjection

@[simp] theorem bottProjection_apply (s : SphereTwo) :
    bottProjection s = bottMatrix s := rfl

/-- The class of the Bott projection in projection-cycle K₀. -/
noncomputable def bottKZero : KTheory.KZeroSpace SphereTwo :=
  bottProjection.toKZero

/-- The pointed reduced part of the Bott projection class. -/
noncomputable def bottReducedKZero (s₀ : SphereTwo) :
    KTheory.ReducedKZeroSpace SphereTwo s₀ :=
  KTheory.KZeroSpace.reducedPart s₀ bottKZero

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
