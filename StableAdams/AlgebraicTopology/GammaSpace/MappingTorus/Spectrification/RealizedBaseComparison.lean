module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.InvariantExtension
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.RealizationNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Actual replacement comparison at every included base point

The forward ordinary Segal comparison preserves the entire included spectral base.
Its actual replacement group map is bijective and preserves ordered stable traces.
-/

open CategoryTheory Limits MonoidalCategory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.MappingTorusLoopClass StableAdams.FreeSequentialSpectra
open StableAdams.SectionedFibrationClassification.BFGamma
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open ClosedMappingTorus

variable {B : GammaSpace.{u}} (f : B ⟶ B)
local notation "R" => GammaSpace.nabla B
local notation "P" => parallelCylinder (𝟙 R) (GammaSpace.nablaMap f)
local notation "Q" => GammaSpace.nabla (gammaCylinder (𝟙 B) f)
local notation "ιP" => StableAdams.FreeSequentialSpectra.base (𝟙 R) (GammaSpace.nablaMap f)
local notation "ιQ" => GammaSpace.nablaMap (gammaBase (𝟙 B) f)
local notation "cmp" => endomorphismComparison f

/-- The forward comparison preserves every literal included spectral base point. -/
theorem endomorphismComparison_base_real (x : |toSSet.obj ((GammaSpace.nabla B).E 0)|) :
    realizedSpectrumMap cmp (realizedSpectrumMap ιP x) = realizedSpectrumMap ιQ x :=
  (ContinuousMap.congr_fun (realizedSpectrumMap_comp ιP cmp) x).symm.trans
    (congrArg (fun m => realizedSpectrumMap m x) (endomorphismComparison_base f))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
