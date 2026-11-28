module

public import StableAdams.AlgebraicTopology.KTheory.BU.HomotopyGroupColimit
public import StableAdams.AlgebraicTopology.KTheory.BU.ConnectingMapStabilization
import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.StableRange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable range: `π_{k+1}(G∞(n)) ≅ π_{k+1}(BU_st)` for `k < 2n`

* `sItC_succ`: `sIt (j+1) = s∞ ∘ sIt j` as continuous maps;
* **`bijective_pi_sIt`**: iterated classifier stabilization `G∞(n) → G∞(n+j)` is bijective on `π_{k+1}` for
  `k < 2n` (`bijective_pi_sInf_stable`, the range only grows with the rank);
* **`bijective_pi_stgS_stable`**: the stage map `stgSC n : G∞(n) → BU_st` is bijective on `π_{k+1}` at every point
  for `k < 2n`. Injectivity: classes equal in `BU_st` agree after a finite stabilization (`exists_stage_homotopyGroup_eq`), which is injective. Surjectivity: a loop in `BU_st` with its base point lifts to
  a late stage `n + j` (`exists_lift_stage_ge`); its base point is the stabilized base point
  (`stgS_injective`, `stgS_sIt`), and its class comes from stage `n` by surjectivity of the stabilization.
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

theorem sItC_succ (n j : ℕ) : sItC n (j + 1) = (sInfGC (n + j)).comp (sItC n j) := rfl

/-- **Iterated stabilization is bijective on `π_{k+1}` for `k < 2n`.** -/
theorem bijective_pi_sIt (n k : ℕ) (hk : k < 2 * n) : ∀ (j : ℕ) (y : Ginf n),
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (sItC n j) y)
  | 0, y => by
    rw [bijective_iff_of_eq (show sItC n 0 = ContinuousMap.id _ from rfl), StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_id]
    exact bijective_id
  | j + 1, y => by
    rw [bijective_iff_of_eq (sItC_succ n j), StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp]
    exact (bijective_pi_sInf_stable (n + j) k (by omega) _).comp (bijective_pi_sIt n k hk j y)

/-- **The stage map `G∞(n) → BU_st` is bijective on `π_{k+1}` in the stable range `k < 2n`.** -/
theorem bijective_pi_stgS_stable (n k : ℕ) (hk : k < 2 * n) (y : Ginf n) :
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1)) (stgSC n) y) := by
  constructor
  · intro b b' h
    obtain ⟨j, hj⟩ := exists_stage_homotopyGroup_eq (k + 1) b b' h
    exact (bijective_pi_sIt n k hk j y).injective hj
  · intro a
    induction a using Quotient.inductionOn with | h γ => ?_
    let F : C((I^ Fin (k + 1)) ⊕ Unit, BUst) :=
      ⟨Sum.elim (fun t => γ t) fun _ => stgS n y, γ.1.continuous.sumElim continuous_const⟩
    obtain ⟨j, g, hg⟩ := exists_lift_stage_ge F n
    have hy : g (Sum.inr ()) = sIt n j y :=
      stgS_injective (n + j) ((hg (Sum.inr ())).trans (stgS_sIt n j y).symm)
    let δ : GenLoop (Fin (k + 1)) (Ginf (n + j)) (sIt n j y) :=
      ⟨g.comp ⟨Sum.inl, continuous_inl⟩, fun t ht => by
        rw [← hy]
        apply stgS_injective (n + j)
        refine (hg (Sum.inl t)).trans ?_
        change γ t = stgS (n + j) (g (Sum.inr ()))
        rw [GenLoop.boundary γ t ht, hg (Sum.inr ())]
        rfl⟩
    obtain ⟨b, hb⟩ := (bijective_pi_sIt n k hk j y).surjective (Quotient.mk _ δ)
    refine ⟨b, ?_⟩
    induction b using Quotient.inductionOn with | h β => ?_
    rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk] at hb ⊢
    obtain ⟨H⟩ := Quotient.exact hb
    refine Quotient.sound ⟨(H.compContinuousMap (stgSC (n + j))).cast ?_ ?_⟩
    · exact ContinuousMap.ext fun t => stgS_sIt n j (β t)
    · exact ContinuousMap.ext fun t => hg (Sum.inl t)

end StableAdams.ConnectiveComplexKTheory.KGeom
