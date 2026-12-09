module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.NorthPoleCollapse
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology Topology.Homotopy unitInterval
open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.NorthPoleCubeCollapse

universe u v

namespace StableAdams.SphereGenLoopComparison

abbrev BasedSphereMap (d : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :=
  {f : C(Sphere d, X) // f (sphereNorthPole d) = x}

def basedHomotopySetoid (d : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :
    Setoid (BasedSphereMap d X x) :=
  Setoid.comap Subtype.val
    ⟨fun f g : C(Sphere d, X) ↦ f.HomotopicRel g {sphereNorthPole d},
      ContinuousMap.HomotopicRel.equivalence⟩

abbrev BasedSphereClasses (d : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :=
  Quotient (basedHomotopySetoid d X x)

/-- The complete comparison for the explicitly named north-pole collapse. -/
structure Comparison (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) where
  mapEquiv : BasedSphereMap (n + 1) X x ≃ Ω^ (Fin (n + 1)) X x
  precomposition (f : BasedSphereMap (n + 1) X x) :
    (mapEquiv f).1 = f.1.comp (northCubeToSphere (n + 1))
  homotopic_iff (f g : BasedSphereMap (n + 1) X x) :
    f.1.HomotopicRel g.1 {sphereNorthPole (n + 1)} ↔
      GenLoop.Homotopic (mapEquiv f) (mapEquiv g)
  classEquiv : BasedSphereClasses (n + 1) X x ≃ HomotopyGroup.Pi (n + 1) X x
  classEquiv_mk (f : BasedSphereMap (n + 1) X x) :
    classEquiv ⟦f⟧ = ⟦mapEquiv f⟧

end StableAdams.SphereGenLoopComparison
