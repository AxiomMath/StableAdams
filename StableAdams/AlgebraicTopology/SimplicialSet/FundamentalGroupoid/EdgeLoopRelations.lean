module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopGenerators
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relations among edge loops of a reduced simplicial set

For a simplicial set `X` with one vertex `x`:

* `edgeLoop_face`: every `2`-simplex `τ` gives `[d₁τ] = [d₀τ] · [d₂τ]` in `π₁(|X|, x)`
  (the realized `2`-simplex is a map from the convex set `Δ²`);
* `edgeLoop_eq_one_of_const`: an edge whose realization is constant (e.g. the basepoint edge of
  a pointed simplicial set) has trivial edge loop.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

open SSet RealizationPiZero

variable {X : SSet.{u}} {x : X _⦋0⦌} (hX : ∀ v : X _⦋0⦌, v = x)

lemma conj_map_edge {m n : ℕ} (s : X _⦋m⦌) (f : ⦋n⦌ ⟶ ⦋m⦌) (a c : Fin (n + 1)) :
    conj (gam hX) (ePath (simplex (X.map f.op s)) a c) =
      conj (gam hX) (ePath (simplex s) (f.toOrderHom a) (f.toOrderHom c)) := by
  refine conj_congr (gam hX) _ _ (funext fun t => ?_)
  rw [ePath_apply, ePath_apply, simplex_map]
  exact congrArg (simplex s) (map_segP f.toOrderHom a c t)

/-- **The `2`-simplex relation** `[d₁τ] = [d₀τ] · [d₂τ]`. -/
theorem edgeLoop_face (τ : X _⦋2⦌) :
    edgeLoop hX (X.δ 1 τ) = edgeLoop hX (X.δ 0 τ) * edgeLoop hX (X.δ 2 τ) := by
  rw [← conj_edge, ← conj_edge, ← conj_edge]
  change conj (gam hX) (ePath (simplex (X.map (SimplexCategory.δ 1).op τ)) 0 1) =
    conj (gam hX) (ePath (simplex (X.map (SimplexCategory.δ 0).op τ)) 0 1) *
      conj (gam hX) (ePath (simplex (X.map (SimplexCategory.δ 2).op τ)) 0 1)
  rw [conj_map_edge, conj_map_edge, conj_map_edge]
  exact (conj_of_homotopic _ (ePath_trans (simplex τ) 0 1 2)).trans (conj_trans _ _ _)

/-- An edge with constant realization has trivial edge loop. -/
theorem edgeLoop_eq_one_of_const (e : X _⦋1⦌) (h : ∀ z, simplex e z = vertex x) :
    edgeLoop hX e = 1 := by
  rw [← conj_edge, conj_congr (gam hX) _ (Path.refl (vertex x)) (funext fun t => h _),
    conj_refl]

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath
