module

public import StableAdams.AlgebraicTopology.SingularHomology.FiberDecomposition
import StableAdams.AlgebraicTopology.KTheory.BU.PathConnected
import StableAdams.AlgebraicTopology.KTheory.BU.SingularColimit
import StableAdams.AlgebraicTopology.KTheory.BU.GrassmannianSimplyConnected
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyDirectSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable classifier `BU_st` and the telescope components are simply connected

* `exists_stage_loop`: every loop in `BU_st = ⋃ₖ G∞(k)` lifts to a loop in a single stage `G∞(k)`. The lift comes
  from compactness of the interval (`Union.exists_lift_of_compact` along the closed embeddings
  `isClosedEmbedding_sInf`); the endpoints agree because the stage map is injective (`stgS_injective`);
* **`simplyConnectedSpace_BUst`**: `BU_st` is simply connected. It is path connected (`pathConnectedSpace_BUst`),
  and each lifted loop is null-homotopic in its stage, which is simply connected (`simplyConnectedSpace_Ginf`);
* **`simplyConnectedSpace_telFibre`**: every virtual-rank component `{vrank = z}` of the telescope is simply
  connected, by the component homeomorphism `fibreStableHomeo z : Fibre vrankC z ≃ₜ BU_st`.

These are the simple-connectivity hypotheses on the components of `Tel` that a homology group completion needs
before it can give a weak equivalence.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Every loop in `BU_st` comes from a loop in a single stage.** -/
theorem exists_stage_loop {x : BUst} (γ : Path x x) :
    ∃ (k : ℕ) (y : Ginf k) (δ : Path y y), stgS k y = x ∧ ∀ t, stgS k (δ t) = γ t := by
  obtain ⟨k, g, hg⟩ := Union.exists_lift_of_compact (X := Ginf) (fun _ => sInf) (fun _ P => padS_sInf P)
    padS_injective (fun _ => inferInstance) (fun _ => isClosedEmbedding_sInf) γ.toContinuousMap
  have h0 : stgS k (g 0) = x := (hg 0).trans γ.source
  have h1 : g 1 = g 0 := stgS_injective k ((hg 1).trans (γ.target.trans h0.symm))
  exact ⟨k, g 0, ⟨g, rfl, h1⟩, h0, hg⟩

/-- **`BU_st` is simply connected.** -/
instance simplyConnectedSpace_BUst : SimplyConnectedSpace BUst := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨pathConnectedSpace_BUst, fun x γ => ?_⟩
  obtain ⟨k, y, δ, rfl, hδ⟩ := exists_stage_loop γ
  have h := (SimplyConnectedSpace.paths_homotopic δ (Path.refl y)).map
    (⟨stgS k, Union.continuous_stg padS k⟩ : C(Ginf k, BUst))
  have e1 : δ.map (Union.continuous_stg padS k) = γ := by ext t; exact hδ t
  have e2 : (Path.refl y).map (Union.continuous_stg padS k) = Path.refl (stgS k y) := by ext; rfl
  rw [e1, e2] at h
  exact h

/-- **Every virtual-rank component of the telescope is simply connected.** -/
instance simplyConnectedSpace_telFibre (z : ℤ) : SimplyConnectedSpace (Fibre vrankC z) :=
  (fibreStableHomeo z).toHomotopyEquiv.simplyConnectedSpace

end StableAdams.ConnectiveComplexKTheory.KGeom
