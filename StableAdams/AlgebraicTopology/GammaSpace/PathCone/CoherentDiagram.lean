module

public import Mathlib.AlgebraicTopology.SimplicialNerve

@[expose] public section

/-!
# Simplices of a coherent diagram

The setting is a coherent diagram `d : K ⟶ SimplicialNerve C` on an arbitrary simplicial set `K`, in
any simplicial category `C`.

Simplices of `K` are its actual elements `σ ∈ K_n` (equivalently maps `Δ[n] → K`, by Yoneda),
never vertex subsets: distinct simplices with equal faces, repeated vertices and degenerate
faces are all allowed.

* `Th n`: the thickening of `ULift (Fin (n + 1))` (Mathlib's `SimplicialThickening` of the lifted
  finite ordinal), and `pt i` the position `i` in it;
* `sx d σ`: the coherent simplex of `σ ∈ K_n`, an enriched functor from `Th n` to `C`;
* `ob d σ i`: the object of `σ` at position `i`, and `Y d σ` the object at its last vertex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SimplicialCategory EnrichedCategory

universe w u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp

/-- The thickening of `[n]` (lifted finite ordinal). -/
abbrev Th (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 1)))

/-- The position `i` of `[n]` in the thickening. -/
abbrev pt {n : ℕ} (i : Fin (n + 1)) : Th.{u} n := ⟨⟨i⟩⟩

variable {C : Type w} [Category.{u} C] [SimplicialCategory C]

section Diagram

variable {K : SSet.{max w u}} (d : K ⟶ SimplicialNerve C)

/-- **The coherent simplex of `σ`**: an enriched functor `T[n] → 𝒞`. -/
abbrev sx {n : ℕ} (σ : K _⦋n⦌) : EnrichedFunctor SSet.{u} (Th.{u} n) C := d.app (op ⦋n⦌) σ

/-- The object at position `i` of `σ`. -/
abbrev ob {n : ℕ} (σ : K _⦋n⦌) (i : Fin (n + 1)) : C := (sx d σ).obj (pt i)

/-- The object at the last vertex of `σ`. -/
abbrev Y {n : ℕ} (σ : K _⦋n⦌) : C := ob d σ (Fin.last n)

end Diagram

end StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.FinSimp

end
