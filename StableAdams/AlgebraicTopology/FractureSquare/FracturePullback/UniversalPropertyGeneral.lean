module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of `Sing` preserves weak equivalences

`isCubicalWeakEquivalence_realSing`: if `g : X ⟶ Y` is a cubical weak equivalence of spaces, so is
`|Sing g| : |Sing X| → |Sing Y|`.
-/

open CategoryTheory Simplicial TensorProduct
 StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory SSet
open scoped Topology

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.ModP

/-- `Sing` followed by realization preserves weak equivalences. -/
lemma isCubicalWeakEquivalence_realSing {X Y : TopCat.{u}} (g : X ⟶ Y)
    (hg : IsCubicalWeakEquivalence g.hom) :
    IsCubicalWeakEquivalence (SSet.toTop.map (TopCat.toSSet.map g)).hom := by
  have hn := congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality g)
  have hgW := StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hg
  refine StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
    (IsWeakHomotopyEquivalence.of_comp_left (KanQuillen.isWeakHomotopyEquivalence_counit Y) ?_)
  change IsWeakHomotopyEquivalence ((TopCat.toSSet ⋙ SSet.toTop).map g ≫ sSetTopAdj.counit.app Y).hom
  rw [hn]
  exact hgW.comp (KanQuillen.isWeakHomotopyEquivalence_counit X)

end StableAdams.ArithmeticFractureSquare.ModP
