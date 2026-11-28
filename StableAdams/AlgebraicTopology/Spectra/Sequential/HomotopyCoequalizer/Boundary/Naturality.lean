module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoopNaturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.CollapseNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
universe u
noncomputable section
namespace StableAdams.HomotopyCoequalizerBoundary
open Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder StableAdams.MappingTorusLoopClass

def positiveBoundary (E : Spectrum.{u}) (f : E ⟶ E) :
    (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1 ⟶ E.stableHomotopyGroup 0 :=
  stableHomotopyGroupMap (collapse (𝟙 E) f) 1 ≫ (Positive.sIso E 1).inv

theorem positiveBoundary_natural {E F : Spectrum.{u}} (f : E ⟶ E) (g : F ⟶ F)
    (h : E ⟶ F) (hh : f ≫ h = h ≫ g) :
    stableHomotopyGroupMap (comparisonCylinder f g h hh) 1 ≫ positiveBoundary F g =
      positiveBoundary E f ≫ stableHomotopyGroupMap h 0 := by
  have hq := congrArg (fun z => stableHomotopyGroupMap z 1)
    (StableAdams.SuspensionBoundaryPushout.collapse_natural h h (a := 𝟙 E) (b := f)
      (a' := 𝟙 F) (b' := g) (by simp) hh)
  rw [stableHomotopyGroupMap_comp,stableHomotopyGroupMap_comp] at hq
  change stableHomotopyGroupMap (comparisonCylinder f g h hh) 1 ≫ stableHomotopyGroupMap (collapse (𝟙 F) g) 1 =
    stableHomotopyGroupMap (collapse (𝟙 E) f) 1 ≫ stableHomotopyGroupMap (suspensionMap h) 1 at hq
  unfold positiveBoundary
  rw [← Category.assoc, hq, Category.assoc, Positive.sIso_inv_natural, ← Category.assoc]
  rfl

end StableAdams.HomotopyCoequalizerBoundary
