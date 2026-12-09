module

public import StableAdams.Topology.Homotopy.Cube.BoundaryHEPDefs

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy
open StableAdams.CubicalRelativeHomotopy StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

universe u

namespace StableAdams.CubicalRelativeHomotopy.OpenBoxPasting

def PastingOutput : Prop :=
  ∀ (n : ℕ) (Y : Type u) [TopologicalSpace Y]
    (f : C(Q n, Y)) (h : C(Boundary n × I, Y)),
    (∀ b, f (boundaryIncl n b) = h (b, 0)) →
    ∃ k : C(Jar n, Y),
      (∀ z : Jar n, (Cube.splitAtLast z.val).1 = 0 →
        k z = f (Cube.splitAtLast z.val).2) ∧
      (∀ (z : Jar n) (b : Boundary n) (t : I),
        Cube.splitAtLast z.val = (t, b.val) → k z = h (b, t))

def CubeHEPOutput : Prop :=
  ∀ n (R : JarRetraction n), CubeHEP.{u} n

end StableAdams.CubicalRelativeHomotopy.OpenBoxPasting
