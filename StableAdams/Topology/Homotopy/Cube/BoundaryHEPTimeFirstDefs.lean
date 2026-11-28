module

public import StableAdams.Topology.Homotopy.Cube.BoundaryHEPDefs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped unitInterval Topology
open StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

universe u

namespace StableAdams.CubeBoundaryHomotopyExtension

def WholeExtension : Prop :=
  ∀ (n : ℕ) (Y : Type u) [TopologicalSpace Y]
    (f : C(Q n, Y)) (h : C(I × Boundary n, Y)),
    (∀ b : Boundary n, h (0, b) = f b.val) →
    ∃ E : C(I × Q n, Y), (∀ x : Q n, E (0, x) = f x) ∧
      ∀ (t : I) (b : Boundary n), E (t, b.val) = h (t, b)

end StableAdams.CubeBoundaryHomotopyExtension
