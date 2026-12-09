module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.SphereGenerator.SuspensionClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.LevelZeroMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdge
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdgeCollapse
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SphereSpectrumGenerator
open PtSSet Spectrum StableAdams.LevelToStableHomotopyGroup StableAdams.GammaSpaceHomotopyTheory.Whitehead
  StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges StableAdams.SuspensionSpectrumHomEquiv

theorem freeMap_eq_freeZeroMap {K L : PtSSet.{u}} (f : K ⟶ L) :
    freeMap f = freeZeroMap f :=
  lift_unique (freeZeroMap f)

theorem freeCircleCollapse_weak :
    IsStableWeakEquivalence (freeZeroMap cO.{u}) := by
  rw [← freeMap_eq_freeZeroMap]
  exact StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.levelWeak_le_stableWeak
    (freeMap_level_weak cO StableAdams.TwoEdgeCircle.cO_weak)

instance circleCollapse_stable_iso :
    IsIso (stableHomotopyGroupMap (freeZeroMap cO.{u}) 1) :=
  freeCircleCollapse_weak 1

def betaO : (freeZero O.{u}).stableHomotopyGroup 1 :=
  inv (stableHomotopyGroupMap (freeZeroMap cO) 1) circleClass

theorem betaO_collapse :
    stableHomotopyGroupMap (freeZeroMap cO.{u}) 1 betaO = circleClass := by
  change (inv (stableHomotopyGroupMap (freeZeroMap cO) 1) ≫ stableHomotopyGroupMap (freeZeroMap cO) 1) circleClass = _
  rw [IsIso.inv_hom_id]
  rfl

theorem vertexMap_trace {R : Spectrum.{u}} (x : (R.E 0).obj (op ⦋0⦌)) :
    stableHomotopyGroupMap (suspensionMap (sphereMap x)) 1 beta =
      (Positive.sIso R 1).hom (vertexStable R x) := by
  rw [sphereMap_trace, sphereMap_stable]

end StableAdams.SphereSpectrumGenerator
