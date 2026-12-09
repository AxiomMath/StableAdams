module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoopClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
  StableAdams.FreeSequentialSpectra.TwoEdges StableAdams.SuspensionSpectrumHomEquiv StableAdams.HomotopyCoequalizerCylinder

variable {R S : Spectrum.{u}} (f : R ⟶ R) (g : S ⟶ S) (h : R ⟶ S)
  (hh : f ≫ h = h ≫ g)
  (x : (R.E 0).obj (op ⦋0⦌)) (y : (S.E 0).obj (op ⦋0⦌))
  (hx : (h.f 0).app _ x = y)
  (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x)
  (d : (toSSet.obj (S.E 0)).Edge ((g.f 0).app _ y) y)
  (hc : SSet.yonedaEquiv.symm c.edge ≫ toSSet.map (h.f 0) =
    SSet.yonedaEquiv.symm d.edge)

def comparisonCylinder : parallelCylinder (𝟙 R) f ⟶ parallelCylinder (𝟙 S) g :=
  cylinderMap h h (by simp) hh

include hx in
theorem intervalFamily_comparison :
    intervalFamily f x ≫ comparisonCylinder f g h hh = intervalFamily g y := by
  rw [intervalFamily, comparisonCylinder, Category.assoc, homotopy_map, ← Category.assoc]
  change ((tensorLeft interval).map (sphereMap x) ≫ (tensorLeft interval).map h) ≫ _ = _
  rw [← (tensorLeft interval).map_comp, sphereMap_natural, hx]
  rfl

include hc in
theorem closingFamily_comparison :
    closingFamily f x c ≫ comparisonCylinder f g h hh = closingFamily g y d := by
  rw [closingFamily, comparisonCylinder, Category.assoc, base_map, ← Category.assoc,
    sphereEdgeHomotopy, parameter_post, hc]
  rfl

include hx hc in
theorem closedFamily_comparison :
    closedFamily f x c ≫ comparisonCylinder f g h hh = closedFamily g y d := by
  apply gluedFamily_unique
  · rw [← Category.assoc, closedFamily_first]
    exact intervalFamily_comparison f g h hh x y hx
  · rw [← Category.assoc, closedFamily_second]
    exact closingFamily_comparison f g h hh x y c d hc

include hx hc in
theorem closedParameter_comparison :
    closedParameter f x c ≫ toSSet.map ((comparisonCylinder f g h hh).f 0) =
      closedParameter g y d := by
  rw [closedParameter, ← parameterReadout_post, closedFamily_comparison f g h hh x y hx c d hc]
  rfl

include hx hc in
theorem closedTrace_natural :
    stableHomotopyGroupMap (comparisonCylinder f g h hh) 1 (closedTrace f x c) =
      closedTrace g y d := by
  refine (stableTrace_map (comparisonCylinder f g h hh) (closedRealLoop f x c)).trans ?_
  apply stableTrace_ext
  intro t
  change SSet.toTop.map (toSSet.map ((comparisonCylinder f g h hh).f 0))
    (SSet.toTop.map (closedParameter f x c) (StableAdams.TwoEdgeCircle.oppositeLoop t)) =
    SSet.toTop.map (closedParameter g y d) (StableAdams.TwoEdgeCircle.oppositeLoop t)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
    closedParameter_comparison f g h hh x y hx c d hc]

end StableAdams.MappingTorusLoopClass
