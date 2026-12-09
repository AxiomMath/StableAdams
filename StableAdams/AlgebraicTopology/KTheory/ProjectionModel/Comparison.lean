module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.Additivity
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.ClopenSplitting
public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.MurrayVonNeumann
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory (VMonoid)

namespace StableAdams.ProjectionKZeroComparison

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]

def projectionMonoid (x₀ : X) : VMonoid C(X, ℂ) →+ VectC X where
  toFun := Quotient.lift (cycleClass x₀) (fun _ _ h ↦ cycleClass_rel x₀ h)
  map_zero' := cycleClass_zero x₀
  map_add' a b := Quotient.inductionOn₂ a b (cycleClass_add x₀)

@[simp] theorem projectionMonoid_mk (x₀ : X)
    (c : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle C(X, ℂ)) :
    projectionMonoid x₀ (VMonoid.mk c) = cycleClass x₀ c := rfl

def theta (x₀ : X) : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace X →+ KZeroS X :=
  Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp (toS.comp (projectionMonoid x₀)))

theorem theta_mk (x₀ : X) (c : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle C(X, ℂ)) :
    theta x₀ (StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZero.mk c) =
      Algebra.GrothendieckAddGroup.of (toS (cycleClass x₀ c)) := by
  exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    (Algebra.GrothendieckAddGroup.of.comp (toS.comp (projectionMonoid x₀)))) (VMonoid.mk c)

end StableAdams.ProjectionKZeroComparison
