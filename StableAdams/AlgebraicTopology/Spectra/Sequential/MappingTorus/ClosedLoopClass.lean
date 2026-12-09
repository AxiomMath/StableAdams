module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.FreeSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoopLevelZero
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges StableAdams.SuspensionSpectrumHomEquiv
  StableAdams.TwoEdgeCircle

variable {R : Spectrum.{u}} (f : R ⟶ R) (x : (R.E 0).obj (op ⦋0⦌))
  (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x)

def closedRealLoop :
    Path (SSet.toTop.map (closedParameter f x c) (realBase O))
      (SSet.toTop.map (closedParameter f x c) (realBase O)) :=
  oppositeLoop.map (SSet.toTop.map (closedParameter f x c)).hom.continuous

def closedTrace : (parallelCylinder (𝟙 R) f).stableHomotopyGroup 1 :=
  stableTrace _ (closedRealLoop f x c)

theorem closedTrace_collapse :
    stableHomotopyGroupMap (collapse (𝟙 R) f) 1 (closedTrace f x c) =
      stableHomotopyGroupMap (basedCollapsed x) 1 (freeTrace O oppositeLoop) := by
  have h₁ := stableTrace_map (collapse (𝟙 R) f) (closedRealLoop f x c)
  have h₂ := stableTrace_map (basedCollapsed x) (x := realBase O) oppositeLoop
  refine h₁.trans ((stableTrace_ext _ _ _ ?_).trans h₂.symm)
  intro t
  change SSet.toTop.map (toSSet.map ((collapse (𝟙 R) f).f 0))
    (SSet.toTop.map (closedParameter f x c) (oppositeLoop t)) =
    SSet.toTop.map (toSSet.map ((basedCollapsed x).f 0)) (oppositeLoop t)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, closedParameter_collapse]
  rfl

theorem basedCollapsed_positive :
    stableHomotopyGroupMap (basedCollapsed x) 1 StableAdams.SphereSpectrumGenerator.betaO =
      (Positive.sIso R 1).hom (vertexStable R x) := by
  unfold basedCollapsed
  rw [stableHomotopyGroupMap_comp, stableHomotopyGroupMap_comp]
  change stableHomotopyGroupMap (suspensionMap (sphereMap x)) 1
    (stableHomotopyGroupMap freeCircleIso.hom 1 (stableHomotopyGroupMap (freeZeroMap cO) 1 StableAdams.SphereSpectrumGenerator.betaO)) = _
  rw [StableAdams.SphereSpectrumGenerator.betaO_collapse]
  exact StableAdams.SphereSpectrumGenerator.vertexMap_trace x

theorem closedTrace_positive :
    stableHomotopyGroupMap (collapse (𝟙 R) f) 1 (closedTrace f x c) =
      (Positive.sIso R 1).hom (vertexStable R x) := by
  rw [closedTrace_collapse, oppositeTrace_eq_betaO]
  exact basedCollapsed_positive x

end StableAdams.MappingTorusLoopClass
