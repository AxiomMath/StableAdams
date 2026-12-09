module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplices of the standard `0`-simplex

`subsingleton_Δ0`: in every degree, `Δ[0]` has at most one simplex.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StdSimplexZeroSubsingleton

open SSet

attribute [-instance] CategoryTheory.catToReflQuiver

variable {m : ℕ} {n : SimplexCategory} {k : SimplexCategoryᵒᵖ}

instance subsingleton_Δ0 (k : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj k) :=
  ⟨fun a b => stdSimplex.objEquiv.injective (by ext x : 3; exact Subsingleton.elim (α := Fin 1) _ _)⟩

end StableAdams.GammaSpaceHomotopyTheory.StdSimplexZeroSubsingleton
