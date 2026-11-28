module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.KTheory.BU.SingularColimit
import Mathlib.Order.CompletePartialOrder
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π_k(BU_st)` is the colimit of `π_k(G∞(m))`: the injectivity half

* `sItC m j : C(G∞(m), G∞(m + j))`, the iterated stabilization, with `stgS_sIt`;
* `exists_lift_stage_ge`: a map from a compact space to `BU_st` lifts continuously to a stage `m + j`, for any
  prescribed lower bound `m`;
* **`exists_stage_homotopyGroup_eq`**: if two classes `b b' ∈ π_k(G∞(m), y)` become equal in `π_k(BU_st)`, they are
  already equal in `π_k(G∞(m + j), sIt y)` for some `j`. The homotopy rel boundary lifts to a stage `m + j`, and
  its ends and boundary agree with the stabilized loops because the stage map is injective.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The iterated stabilization as a bundled map. -/
def sItC (m j : ℕ) : C(Ginf m, Ginf (m + j)) := ⟨sIt m j, continuous_sIt m j⟩

theorem stgS_sIt (m j : ℕ) (P : Ginf m) : stgS (m + j) (sIt m j P) = stgS m P :=
  Subtype.ext (padS_sIt m j P)

/-- **Compact families in `BU_st` lift to any sufficiently late stage.** -/
theorem exists_lift_stage_ge {K : Type} [TopologicalSpace K] [CompactSpace K] (f : C(K, BUst)) (m : ℕ) :
    ∃ (j : ℕ) (g : C(K, Ginf (m + j))), ∀ p, stgS (m + j) (g p) = f p := by
  obtain ⟨N, hN⟩ := Union.exists_stage_of_compact (X := Ginf) (fun _ => sInf) (fun _ P => padS_sInf P)
    padS_injective (fun _ => inferInstance) f f.continuous
  have hM : range f ⊆ range (stgS (m + N)) :=
    hN.trans (Union.range_stg_mono (X := Ginf) (fun _ => sInf) (fun _ P => padS_sInf P) (Nat.le_add_left N m))
  choose g hg using fun p => hM ⟨p, rfl⟩
  refine ⟨N, ⟨g, ?_⟩, hg⟩
  rw [(Union.isClosedEmbedding_stg (X := Ginf) (fun _ => sInf) (fun _ P => padS_sInf P) padS_injective
    (fun _ => isClosedEmbedding_sInf) (m + N)).isEmbedding.continuous_iff]
  exact f.continuous.congr fun p => (hg p).symm

/-- **Classes that agree in `π_k(BU_st)` agree at a finite stage.** -/
theorem exists_stage_homotopyGroup_eq (k : ℕ) {m : ℕ} {y : Ginf m} (b b' : HomotopyGroup (Fin k) (Ginf m) y)
    (h : StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (stgSC m) y b = StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (stgSC m) y b') :
    ∃ j, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (sItC m j) y b = StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin k) (sItC m j) y b' := by
  induction b using Quotient.inductionOn with | h δ => ?_
  induction b' using Quotient.inductionOn with | h δ' => ?_
  rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk] at h
  obtain ⟨F⟩ := Quotient.exact h
  obtain ⟨j, G, hG⟩ := exists_lift_stage_ge F.toHomotopy.toContinuousMap m
  refine ⟨j, ?_⟩
  rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk]
  refine Quotient.sound ⟨{
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := fun t => stgS_injective (m + j) (by
      rw [hG (0, t)]; exact (F.apply_zero t).trans (stgS_sIt m j (δ t)).symm)
    map_one_left := fun t => stgS_injective (m + j) (by
      rw [hG (1, t)]; exact (F.apply_one t).trans (stgS_sIt m j (δ' t)).symm)
    prop' := fun s t ht => stgS_injective (m + j) (by
      change stgS (m + j) (G (s, t)) = stgS (m + j) (sIt m j (δ t))
      rw [hG (s, t), stgS_sIt]
      exact F.prop' s t ht) }⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
