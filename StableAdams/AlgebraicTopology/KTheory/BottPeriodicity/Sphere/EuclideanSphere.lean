module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Sphere.FatWedgeCofiber
public import StableAdams.AlgebraicTopology.KTheory.Sphere.OddSphere.SphereAddTwo
public import StableAdams.Topology.Sphere.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.WittVector.IsPoly
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottOddSphereGroups
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPowerGeometry

namespace StableAdams.SphereBottPeriodicity

theorem spherePreconnected (m : ℕ) (hm : 0 < m) : PreconnectedSpace (Sphere m) := by
  apply Subtype.preconnectedSpace
  apply isPreconnected_sphere
  exact Module.one_lt_rank_of_one_lt_finrank (by simpa using Nat.succ_lt_succ hm)

theorem sphereBasepoint_val (m : ℕ) (hm : 0 < m) (x y : Sphere m)
    (c : ReducedKZeroSpace (Sphere m) x) :
    (sphereReducedKZeroBasepointEquiv m hm x y c).1 = c.1 := rfl

def sphereBottStep (m : ℕ) (hm : 0 < m) :
    ReducedKZeroSpace (Sphere m) (spherePoint m) ≃+
      ReducedKZeroSpace (Sphere (m + 2)) (spherePoint (m + 2)) := by
  letI := spherePreconnected m hm
  exact (reducedConeBott (spherePoint m)).trans
    (sphereBottConeSphereReducedKZeroEquiv m hm (spherePoint m))

end StableAdams.SphereBottPeriodicity
