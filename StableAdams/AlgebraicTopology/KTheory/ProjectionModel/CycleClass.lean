module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.ClassifyingMonoid
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.GrothendieckGroup
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Functoriality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology
open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ProjectionKZeroComparison

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory (isStarProjection_map)

local notation "PCycle" => StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle

variable {X : Type} [TopologicalSpace X]

def evaluation (x : X) : C(X, ℂ) →⋆ₙ+* ℂ where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def matrixFamily (c : PCycle C(X, ℂ)) :
    C(X, Matrix (Fin c.size) (Fin c.size) ℂ) :=
  ⟨fun x ↦ c.proj.map (evaluation x),
    continuous_pi fun i ↦ continuous_pi fun j ↦ (c.proj i j).continuous⟩

theorem matrixFamily_projection (c : PCycle C(X, ℂ)) (x : X) :
    IsStarProjection (matrixFamily c x) :=
  isStarProjection_map (evaluation x) c.isProj

theorem continuous_rank (c : PCycle C(X, ℂ)) :
    Continuous fun x ↦ (matrixFamily c x).rank := by
  rw [Nat.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
  have h : (fun x ↦ ((matrixFamily c x).rank : ℝ)) =
      fun x ↦ ((matrixFamily c x).trace).re := by
    funext x
    rw [← rank_eq_trace (matrixFamily_projection c x).isIdempotentElem]
    simp
  rw [Function.comp_def, h]
  exact Complex.continuous_re.comp (matrixFamily c).continuous.matrix_trace

theorem rank_constant [PreconnectedSpace X] (c : PCycle C(X, ℂ)) (x y : X) :
    (matrixFamily c x).rank = (matrixFamily c y).rank :=
  ((IsLocallyConstant.iff_continuous _).mpr (continuous_rank c)).apply_eq_of_preconnectedSpace x y

def grassFamily [PreconnectedSpace X] (x₀ : X) (c : PCycle C(X, ℂ)) :
    C(X, Grass (matrixFamily c x₀).rank c.size) :=
  ⟨fun x ↦ ⟨matrixFamily c x, matrixFamily_projection c x, rank_constant c x x₀⟩,
    (matrixFamily c).continuous.subtype_mk _⟩

def cycleClass [CompactSpace X] [PreconnectedSpace X]
    (x₀ : X) (c : PCycle C(X, ℂ)) : VectC X :=
  ⟨(matrixFamily c x₀).rank, ⟦ginfC (grassFamily x₀ c)⟧⟩

end StableAdams.ProjectionKZeroComparison
