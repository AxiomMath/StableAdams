module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KanComplexW
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classical interpretation of the singular criterion

For a continuous map `f : Y → Z` of arbitrary topological spaces (`TopCat.{u}`),
`riouW_baselineSingular_iff_isWeakHomotopyEquivalence` shows that Riou's `W` (the
fundamental-groupoid Kan test) of the baseline singular map `TopCat.toSSet.map f` holds iff `f`
satisfies the project predicate `IsWeakHomotopyEquivalence`. The proof composes `riouW_iff_kanW`
with `kanW_sing_iff`.
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

/-- Riou's `W` of the baseline singular map `TopCat.toSSet.map f` holds iff `f` is a weak homotopy
equivalence. -/
theorem riouW_baselineSingular_iff_isWeakHomotopyEquivalence {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    Models.Riou.W (TopCat.toSSet.map f) ↔ IsWeakHomotopyEquivalence f.hom :=
  (SimplicialModelFunctionComplex.riouW_iff_kanW _).trans (kanW_sing_iff f)

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
