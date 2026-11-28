module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CofibrantPair
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.ModelStructure
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.ArithmeticFractureSquare.ParallelPairModel
open scoped StableAdams.ArithmeticFractureSquare.ParallelPairModel

universe u v w
noncomputable section

namespace StableAdams.HomotopyCoequalizerCylinder

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

theorem coequalizerComparison_eq {X Y : WalkingParallelPair ⥤ Stable.{u}}
    (g : X ⟶ Y) :
    coequalizerComparison (g.app zero) (g.app one) (g.naturality left)
      (g.naturality right) = coequalizerMap (C := Stable.{u}) g := by
  apply coequalizer.hom_ext
  exact (coequalizerComparison_π _ _ _ _).trans (π_coequalizerMap g).symm

end StableAdams.HomotopyCoequalizerCylinder
