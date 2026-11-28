module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.Topology.Category.CGWH.SerreFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory HomotopicalAlgebra

universe u

namespace StableAdams.ArithmeticFractureSquare.OrdinarySerreCriterion

open SSet.modelCategoryQuillen

theorem baseline_iff {E B : TopCat.{u}} (g : E ⟶ B) :
    Fibration (TopCat.toSSet.map g) ↔ Serre.IsSerreFibration g.hom := by
  constructor
  · intro hg
    have hrlp : SSet.modelCategoryQuillen.J.rlp (TopCat.toSSet.map g) := by
      simpa only [fibration_iff, fibrations_eq] using hg
    exact SerreSingularTransport.isSerreFibration_of_isSerre
      (StableAdams.GammaSpaceHomotopyTheory.TopModel.isSerre_of_rlp g hrlp)
  · exact SerreSingularTransport.isKanFibration_toSSet_map g

end StableAdams.ArithmeticFractureSquare.OrdinarySerreCriterion
