module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.CycleClass
public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.RectangularEquiv
import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.RangeBundle
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology
open StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory (Cycle)

namespace StableAdams.ProjectionKZeroComparison

local notation "PCycle" => StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle

variable {X : Type} [TopologicalSpace X]

def entryFamily {M N : ℕ} (v : Matrix (Fin M) (Fin N) C(X, ℂ)) :
    C(X, Matrix (Fin M) (Fin N) ℂ) :=
  ⟨fun x ↦ v.map (evaluation x),
    continuous_pi fun i ↦ continuous_pi fun j ↦ (v i j).continuous⟩

theorem entryFamily_gram {c d : PCycle C(X, ℂ)}
    (v : Matrix (Fin d.size) (Fin c.size) C(X, ℂ))
    (h : vᴴ * v = c.proj) (x : X) :
    (entryFamily v x)ᴴ * entryFamily v x = matrixFamily c x := by
  change (v.map (evaluation x))ᴴ * v.map (evaluation x) = c.proj.map (evaluation x)
  rw [← Matrix.conjTranspose_map (f := (evaluation x : C(X, ℂ) → ℂ))
    (fun a ↦ map_star (evaluation x) a), ← Matrix.map_mul, h]

theorem entryFamily_cogram {c d : PCycle C(X, ℂ)}
    (v : Matrix (Fin d.size) (Fin c.size) C(X, ℂ))
    (h : v * vᴴ = d.proj) (x : X) :
    entryFamily v x * (entryFamily v x)ᴴ = matrixFamily d x := by
  change v.map (evaluation x) * (v.map (evaluation x))ᴴ = d.proj.map (evaluation x)
  rw [← Matrix.conjTranspose_map (f := (evaluation x : C(X, ℂ) → ℂ))
    (fun a ↦ map_star (evaluation x) a), ← Matrix.map_mul, h]

def grassFamilyOfRank (c : PCycle C(X, ℂ)) (n : ℕ)
    (h : ∀ x, (matrixFamily c x).rank = n) : C(X, Grass n c.size) :=
  ⟨fun x ↦ ⟨matrixFamily c x, matrixFamily_projection c x, h x⟩,
    (matrixFamily c).continuous.subtype_mk _⟩

theorem cycleClass_eq_of_rank [CompactSpace X] [PreconnectedSpace X]
    (x₀ : X) (c : PCycle C(X, ℂ)) (n : ℕ)
    (h : ∀ x, (matrixFamily c x).rank = n) :
    cycleClass x₀ c = (⟨n, ⟦ginfC (grassFamilyOfRank c n h)⟧⟩ : VectC X) := by
  cases h x₀
  rfl

theorem rank_eq_of_rectMvN {c d : PCycle C(X, ℂ)}
    (h : Cycle.RectMvN c d) (x : X) :
    (matrixFamily c x).rank = (matrixFamily d x).rank := by
  obtain ⟨v, hv, hw⟩ := h
  have e : ((matrixFamily c x).rank : ℂ) = (matrixFamily d x).rank := by
    rw [rank_eq_trace (matrixFamily_projection c x).isIdempotentElem,
      rank_eq_trace (matrixFamily_projection d x).isIdempotentElem,
      ← entryFamily_gram v hv x, ← entryFamily_cogram v hw x, Matrix.trace_mul_comm]
  exact_mod_cast e

theorem cycleClass_eq_of_rectMvN [CompactSpace X] [PreconnectedSpace X]
    (x₀ : X) {c d : PCycle C(X, ℂ)} (h : Cycle.RectMvN c d) :
    cycleClass x₀ c = cycleClass x₀ d := by
  let n := (matrixFamily c x₀).rank
  have hc : ∀ x, (matrixFamily c x).rank = n := fun x ↦ rank_constant c x x₀
  have hd : ∀ x, (matrixFamily d x).rank = n :=
    fun x ↦ (rank_eq_of_rectMvN h x).symm.trans (hc x)
  rw [cycleClass_eq_of_rank x₀ c n hc, cycleClass_eq_of_rank x₀ d n hd]
  obtain ⟨v, hv, hw⟩ := h
  exact congrArg (Sigma.mk n) (Quotient.sound
    (homotopic_of_rectangular_projection_isometry
      (grassFamilyOfRank c n hc) (grassFamilyOfRank d n hd) (entryFamily v)
      (entryFamily_gram v hv) (entryFamily_cogram v hw)))

theorem cycleClass_rel [CompactSpace X] [PreconnectedSpace X]
    (x₀ : X) {c d : PCycle C(X, ℂ)} (h : Cycle.Rel c d) :
    cycleClass x₀ c = cycleClass x₀ d :=
  cycleClass_eq_of_rectMvN x₀ (Cycle.RectMvN.of_rel h)

end StableAdams.ProjectionKZeroComparison
