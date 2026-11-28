module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Adjunction
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SkeletonComparison
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Functor Limits Simplicial HomotopicalAlgebra

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace StableAdams.PicardGammaSpace.PicardOverBase

open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet
attribute [local instance] StableAdams.SectionedFibrationClassification.BFGamma.bfModel

def rawFunctor : Over CoCart.NFin.{u} ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}) :=
  CommaRect.Lfun ⋙
    (whiskeringLeft StableAdams.GammaSpaceHomotopyTheory.FinPt CoCart.FinS.{u} SSet.{u}).obj
      (finPtOfGamma ⋙ AsSmall.up)

end StableAdams.PicardGammaSpace.PicardOverBase
