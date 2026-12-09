module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Hammock
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-out-of-three along a natural transformation; the constant-simplex operator

* `transfer`: for a natural transformation `α : F ⟶ G` of functors `Δᵒᵖ ⥤ SSet` whose components
  at `k` and `k'` are weak, `F.map θ` is weak iff `G.map θ` is, for every `θ : k ⟶ k'`;
* `θc q : [0] ⟶ [q]` in `Δᵒᵖ`, the opposite of `toZeroD q : [q] → [0]`: the operator of the
  constant `q`-simplices.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.ConstDeg

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd

/-! ### Two-out-of-three along a natural transformation -/

lemma transfer {F G : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : F ⟶ G) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') (h0 : SSetW.IsWeakEquivalence (α.app k))
    (h1 : SSetW.IsWeakEquivalence (α.app k')) :
    SSetW.IsWeakEquivalence (F.map θ) ↔ SSetW.IsWeakEquivalence (G.map θ) := by
  have hn := α.naturality θ
  constructor
  · intro h
    refine SSetW.IsWeakEquivalence.of_comp_right h0 ?_
    rw [← hn]
    exact h.comp h1
  · intro h
    refine SSetW.IsWeakEquivalence.of_comp_left h1 ?_
    rw [hn]
    exact h0.comp h

variable {M : Type u} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]

instance : (TFc M).ContainsIdentities := ⟨fun X => (trivialFibrations M).id_mem X.obj⟩
instance : (TCc M).ContainsIdentities := ⟨fun X => (trivialCofibrations M).id_mem X.obj⟩

/-- The constant-`q`-simplex operator `[0] ← [q]` in `Δᵒᵖ`. -/
abbrev θc (q : ℕ) : (op (SimplexCategory.mk 0) : SimplexCategoryᵒᵖ) ⟶ op (SimplexCategory.mk q) :=
  (toZeroD q).op

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.ConstDeg
