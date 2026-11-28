module

public import StableAdams.Topology.Sphere.Hemisphere.Equator
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contract the literal closed hemispheres to a selected equator point

A contraction to an arbitrary chosen point follows from contractibility
and path connectedness. The upper and lower instances use the already
constructed homeomorphisms with the closed two-disk.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

/-- Contract a contractible space to any specified point. -/
def contractToPoint (Y : Type*) [TopologicalSpace Y]
    [ContractibleSpace Y] (y₀ : Y) :
    ContinuousMap.Homotopy (ContinuousMap.id Y)
      (ContinuousMap.const Y y₀) := by
  let : Nonempty Y := ⟨y₀⟩
  let h := id_nullhomotopic Y
  let y := Classical.choose h
  have hy := Classical.choose_spec h
  have hconst : (ContinuousMap.const Y y).Homotopic
      (ContinuousMap.const Y y₀) :=
    ContinuousMap.homotopic_const_iff.mpr
      (PathConnectedSpace.joined y y₀)
  exact Classical.choice (hy.trans hconst)

/-- Contract the exact upper hemisphere to the selected equator point. -/
def upperContractToEquator (z : Equator) :
    ContinuousMap.Homotopy (ContinuousMap.id Upper)
      (ContinuousMap.const Upper (equatorToUpper z)) := by
  let : ContractibleSpace DiskTwo := Metric.contractibleSpace_closedBall (by norm_num)
  let : ContractibleSpace Upper := upperDiskHomeomorph.symm.contractibleSpace
  exact contractToPoint Upper (equatorToUpper z)

/-- Contract the exact lower hemisphere to the same equator point. -/
def lowerContractToEquator (z : Equator) :
    ContinuousMap.Homotopy (ContinuousMap.id Lower)
      (ContinuousMap.const Lower (equatorToLower z)) := by
  let : ContractibleSpace DiskTwo := Metric.contractibleSpace_closedBall (by norm_num)
  let : ContractibleSpace Lower := lowerDiskHomeomorph.symm.contractibleSpace
  exact contractToPoint Lower (equatorToLower z)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
