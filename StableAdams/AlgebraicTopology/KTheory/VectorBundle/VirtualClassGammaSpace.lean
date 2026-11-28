module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.SimplicialOperadAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of topological simplices and pullback of virtual classes

* `dlMap θ : C(Dl q', Dl q)`: the continuous map of topological simplices induced by a simplicial
  operator `θ : q ⟶ q'`;
* `kpullS_id'`: pullback of virtual classes along the identity is the identity.
-/

noncomputable section

open CategoryTheory Simplicial Opposite Finset StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.Op

open scoped Classical

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual

/-- The continuous map of topological simplices induced by a simplicial operator. -/
abbrev dlMap {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') : C(Dl q', Dl q) := (SimplexCategory.toTop.{0}.map θ.unop).hom

theorem kpullS_id' {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (x : KZeroS Y) :
    kpullS (ContinuousMap.id Y) x = x := by
  induction x using AddLocalization.ind with | H y => ?_
  obtain ⟨a, b⟩ := y
  rw [mkKS_eq, map_sub, kpullS_of, kpullS_of, vpull_id, vpull_id]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.Op
