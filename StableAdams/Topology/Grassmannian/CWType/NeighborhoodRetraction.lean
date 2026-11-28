module

public import StableAdams.Topology.Grassmannian.CWType.SpectralProjection
public import StableAdams.Topology.Grassmannian.Finite
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Set Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.SequentialMappingCone.GrassmannianNeighborhood

variable {N : ℕ}

def gapRank (A : gap N) : ℕ := (projection A.1).rank

theorem continuous_gapRank : Continuous (gapRank : gap N → ℕ) := by
  rw [Nat.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
  have he : (fun A : gap N ↦ (gapRank A : ℝ)) = fun A ↦ (projection A.1).trace.re := by
    funext A
    rw [← rank_eq_trace (projection_isStarProjection A.1 A.2).isIdempotentElem]
    simp only [gapRank, Complex.natCast_re]
  rw [Function.comp_def, he]
  exact Complex.continuous_re.comp continuous_projection_gap.matrix_trace

def rankRegion (n N : ℕ) : Set (gap N) := {A | gapRank A = n}

theorem isOpen_rankRegion (n N : ℕ) : IsOpen (rankRegion n N) :=
  (isOpen_discrete ({n} : Set ℕ)).preimage continuous_gapRank

def neighborhood (n N : ℕ) : Set (Mat N) := Subtype.val '' rankRegion n N

theorem isOpen_neighborhood (n N : ℕ) : IsOpen (neighborhood n N) :=
  (isOpen_gap N).isOpenMap_subtype_val _ (isOpen_rankRegion n N)

theorem mem_neighborhood_iff (n : ℕ) (A : Mat N) :
    A ∈ neighborhood n N ↔ A ∈ gap N ∧ (projection A).rank = n := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.2, hP⟩
  · rintro ⟨hA, hr⟩
    exact ⟨⟨A, hA⟩, hr, rfl⟩

theorem grass_mem_neighborhood (n N : ℕ) (P : Grass n N) : P.1 ∈ neighborhood n N := by
  apply (mem_neighborhood_iff n P.1).mpr
  refine ⟨projection_mem_gap P.1 P.2.1, ?_⟩
  rw [projection_fixed P.1 P.2.1]
  exact P.2.2

def grassInclusion (n N : ℕ) : C(Grass n N, neighborhood n N) :=
  ⟨fun P ↦ ⟨P.1, grass_mem_neighborhood n N P⟩, continuous_subtype_val.subtype_mk _⟩

def grassRetraction (n N : ℕ) : C(neighborhood n N, Grass n N) where
  toFun A := ⟨projection A.1, projection_isStarProjection A.1
    ((mem_neighborhood_iff n A.1).mp A.2).1, ((mem_neighborhood_iff n A.1).mp A.2).2⟩
  continuous_toFun := by
    have hc : Continuous fun A : neighborhood n N ↦
        (⟨A.1, ((mem_neighborhood_iff n A.1).mp A.2).1⟩ : gap N) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_projection_gap.comp hc).subtype_mk _

@[simp] theorem grassRetraction_inclusion (n N : ℕ) (P : Grass n N) :
    grassRetraction n N (grassInclusion n N P) = P :=
  Subtype.ext (projection_fixed P.1 P.2.1)

end StableAdams.SequentialMappingCone.GrassmannianNeighborhood
