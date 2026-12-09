module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SingularProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidRetractionMayMap
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.AlgebraicPermutativeCategories
open StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.AnalyticMiddle

noncomputable section
set_option autoImplicit false

namespace StableAdams.RankOneFiberDegree

def diagonalMayLeg (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :
    diagSing Z ⟶ TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z)) :=
  mayLeg Z

theorem diagonalMayLeg_eq (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :
    diagonalMayLeg Z = mayLeg Z := rfl

theorem diagonalMayLeg_natural {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Z ⟶ Z') :
    diagSingMap f ≫ diagonalMayLeg Z' =
      diagonalMayLeg Z ≫
        TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map f)) :=
  mayLeg_natural f

end StableAdams.RankOneFiberDegree
