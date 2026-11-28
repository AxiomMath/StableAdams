module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SkeletonComparison
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.PicardGammaSpace.PicardOverBase

open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet
attribute [local instance] StableAdams.SectionedFibrationClassification.BFGamma.bfModel

def base : CoCart.FinS.{u} ⥤ StableAdams.GammaSpaceHomotopyTheory.FinPt :=
  AsSmall.down ⋙ finPtToGamma

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})

end StableAdams.PicardGammaSpace.PicardOverBase
