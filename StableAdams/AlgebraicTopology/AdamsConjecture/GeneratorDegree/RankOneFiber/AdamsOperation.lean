module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.UncompletedAnalyticSource
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Collapse transport of a commuting square

`collapse_sq`: a commuting square `f ≫ g = h ≫ f` of simplicial sets, lifted to universe one,
still commutes after the inactive collapse `collapseIsoOfNot` of its target, for a collapse
condition `c` that does not hold.
-/

open CategoryTheory CategoryTheory.Limits Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.RankOneFiberDegree
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
open StableAdams.EtaleHomotopyType.AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal

set_option maxHeartbeats 4000000

variable (k : ℕ) (hk : 0 < k)

/-- Collapse transport of a commuting square (generic). -/
theorem collapse_sq {c : Prop} (hc : ¬ c) {K E : SSet.{0}} (f : K ⟶ E) (g : E ⟶ E) (h : K ⟶ K)
    (hfg : f ≫ g = h ≫ f) :
    (SSet.uliftFunctor.{1, 0}.map f ≫ (collapseIsoOfNot hc (idU.obj E)).inv) ≫
        (collapseF c).map (SSet.uliftFunctor.{1, 0}.map g) =
      SSet.uliftFunctor.{1, 0}.map h ≫ SSet.uliftFunctor.{1, 0}.map f ≫ (collapseIsoOfNot hc (idU.obj E)).inv := by
  have e := collapse_iso_natural hc (SSet.uliftFunctor.{1, 0}.map g)
  have hn : (collapseIsoOfNot hc (idU.obj E)).inv ≫ (collapseF c).map (SSet.uliftFunctor.{1, 0}.map g) =
      SSet.uliftFunctor.{1, 0}.map g ≫ (collapseIsoOfNot hc (idU.obj E)).inv :=
    (Iso.inv_comp_eq _).mpr (((Iso.eq_comp_inv _).mpr e).trans (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (SSet.uliftFunctor.{1, 0}.map f ≫ ·) hn).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (collapseIsoOfNot hc (idU.obj E)).inv)
      ((SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans ((congrArg SSet.uliftFunctor.{1, 0}.map hfg).trans
        (SSet.uliftFunctor.{1, 0}.map_comp _ _)))).trans (Category.assoc _ _ _))))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal
