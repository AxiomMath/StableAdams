module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.SingularColimit
public import Mathlib.Topology.Homotopy.HomotopyGroup
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cube loops in the telescope lift to a stage

`Tel` is the union of copies `stgT a : M → Tel` of `M = Σ n, G∞(n)`, glued along `shiftT`
(prepend-unit).

* **`exists_stage_genLoop_Tel`**: for every `k` and every base point `x`, a cube loop
  `γ : GenLoop (Fin k) Tel x` is the image under some stage `stgT a` of a cube loop in `M` based at
  a point `p` with `stgT a p = x`.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- Cube loops in `Tel` lift, with their base point, to a single stage. -/
theorem exists_stage_genLoop_Tel (k : ℕ) {x : Tel} (γ : GenLoop (Fin k) Tel x) :
    ∃ (a : ℕ) (p : MSig) (δ : GenLoop (Fin k) MSig p), stgT a p = x ∧ ∀ t, stgT a (δ t) = γ t := by
  let F : C((I^ Fin k) ⊕ Unit, Tel) :=
    ⟨Sum.elim (fun t => γ t) fun _ => x, γ.1.continuous.sumElim continuous_const⟩
  obtain ⟨a, g, hg⟩ := exists_liftTel F
  have hy : stgT a (g (Sum.inr ())) = x := hg (Sum.inr ())
  refine ⟨a, g (Sum.inr ()), ⟨g.comp ⟨Sum.inl, continuous_inl⟩, fun t ht => ?_⟩, hy, fun t => hg (Sum.inl t)⟩
  apply stgT_injective a
  refine (hg (Sum.inl t)).trans ?_
  change γ t = stgT a (g (Sum.inr ()))
  rw [GenLoop.boundary γ t ht]
  exact hy.symm

end StableAdams.ConnectiveComplexKTheory.KGeom
