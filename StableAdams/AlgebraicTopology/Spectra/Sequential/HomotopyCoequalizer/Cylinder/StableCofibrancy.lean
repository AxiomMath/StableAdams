module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CofibrantPair
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Cofibrancy
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra MonoidalCategory MonoidalClosed StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SpEnr
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.SimplicialModelData
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.ArithmeticFractureSquare.ParallelPairModel
open scoped StableAdams.ArithmeticFractureSquare.ParallelPairModel

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.SuspensionBoundaryPushout
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SignedWordHammockDiagram.StrictSimplicial.spectrumSimplicial
abbrev Stable := StableAdams.HomotopyCoequalizerCylinder.Stable
attribute [local instance] SequentialStableModelStructure.stableModelCategory SequentialStableModelStructure.stableSimplicialCategory

theorem stable_strict_zero_cof (E : Stable.{u}) [IsCofibrant E] :
    Spectrum.IsStrictCofibration (Spectrum.fromZero E) :=
  (cofibration_iff (C := Stable) _).1
    ((isCofibrant_iff_of_isInitial (C := Stable) (Spectrum.fromZero E) Spectrum.isInitialZero).1 inferInstance)

theorem stable_cylinder_cof {E F : Stable.{u}} (a b : E ⟶ F)
    [IsCofibrant E] [IsCofibrant F] : IsCofibrant (parallelCylinder a b : Stable.{u}) := by
  apply (isCofibrant_iff_of_isInitial (Spectrum.fromZero _) Spectrum.isInitialZero).2
  exact (cofibration_iff (C := Stable) _).2
    (StableAdams.SequentialDerivedCoequalizer.cylinder_strict_cofibrant a b (stable_strict_zero_cof E) (stable_strict_zero_cof F))

end StableAdams.SuspensionBoundaryPushout
