module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.CycleClass
import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.MurrayVonNeumann
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology
open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ProjectionKZeroComparison

variable {X : Type} [TopologicalSpace X] {n N : ℕ}

def projectionEntries (f : C(X, Grass n N)) : Matrix (Fin N) (Fin N) C(X, ℂ) :=
  fun i j ↦ ⟨fun x ↦ (f x).1 i j, by
    have h : Continuous (fun x ↦ (f x).1) := continuous_subtype_val.comp f.continuous
    exact (continuous_apply j).comp ((continuous_apply i).comp h)⟩

theorem projectionEntries_isProj (f : C(X, Grass n N)) :
    IsStarProjection (projectionEntries f) := by
  constructor
  · ext i j x
    have h := congrFun (congrFun (f x).2.1.isIdempotentElem i) j
    simpa [projectionEntries, Matrix.mul_apply] using h
  · ext i j x
    have h := congrFun (congrFun (f x).2.1.isSelfAdjoint i) j
    simpa [projectionEntries, Matrix.star_apply] using h

def ofGrass (f : C(X, Grass n N)) : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle C(X, ℂ) :=
  ⟨N, projectionEntries f, projectionEntries_isProj f⟩

theorem matrixFamily_ofGrass (f : C(X, Grass n N)) (x : X) :
    matrixFamily (ofGrass f) x = (f x).1 := rfl

theorem cycleClass_ofGrass [CompactSpace X] [PreconnectedSpace X]
    (x₀ : X) (f : C(X, Grass n N)) :
    cycleClass x₀ (ofGrass f) = (⟨n, ⟦ginfC f⟧⟩ : VectC X) := by
  have hr : ∀ x, (matrixFamily (ofGrass f) x).rank = n := fun x ↦ (f x).2.2
  rw [cycleClass_eq_of_rank x₀ (ofGrass f) n hr]
  have hf : grassFamilyOfRank (ofGrass f) n hr = f := by
    apply ContinuousMap.ext
    intro x
    rfl
  rw [hf]
  rfl

end StableAdams.ProjectionKZeroComparison
