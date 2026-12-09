module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialCategory.SingularRealizationReplacement
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The replacement functor `Q` preserves weak equivalences

`qo_weak`: the functor `Q = ProperModelDerivedPullback.Qo` on simplicial sets preserves weak
equivalences. Its unit `η` is a natural weak equivalence (`η_weak`), so this follows by
two-out-of-three.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SimplicialCategory
  HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SingularRealizationWeakEquivalence

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ

attribute [local instance] KanQuillen.modelCategory

/-- `Q` preserves weak equivalences. -/
theorem qo_weak {K K' : SSet.{u + 1}} (f : K ⟶ K') (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (ProperModelDerivedPullback.Qo.map f) := by
  have h1 := η_weak K
  have h2 : SSetW.IsWeakEquivalence (η.app K ≫ ProperModelDerivedPullback.Qo.map f) := by
    rw [← η.naturality f]
    exact hf.comp (η_weak K')
  exact SSetW.IsWeakEquivalence.of_comp_right h1 h2

end StableAdams.GammaSpaceHomotopyTheory.SingularRealizationWeakEquivalence
