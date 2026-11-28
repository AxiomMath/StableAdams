module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The topological simplices `Dl q`

`Dl q` is the topological `q`-simplex indexed by an object `q` of `SimplexCategoryᵒᵖ`. It is compact
and Hausdorff.
-/

noncomputable section

open Finsupp Equiv CategoryTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.Op

open scoped Classical

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual

variable (X : Type) [TopologicalSpace X]

variable {X}

/-- The topological `q`-simplex. -/
abbrev Dl (q : SimplexCategoryᵒᵖ) : Type := SimplexCategory.toTop.{0}.obj q.unop

instance (q : SimplexCategoryᵒᵖ) : CompactSpace (Dl q) :=
  (SimplexCategory.toTopSet.{0} q.unop).symm.compactSpace

instance (q : SimplexCategoryᵒᵖ) : T2Space (Dl q) :=
  (SimplexCategory.toTopSet.{0} q.unop).isEmbedding.t2Space

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.Op
