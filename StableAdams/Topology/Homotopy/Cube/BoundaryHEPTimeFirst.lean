module

public import StableAdams.Topology.Homotopy.Cube.BoundaryHEPTimeFirstDefs
import StableAdams.Topology.Homotopy.Cube.BoundaryHEP
import StableAdams.Topology.Homotopy.Cube.OpenBox.Retraction

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped unitInterval Topology
open StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

universe u

namespace StableAdams.CubeBoundaryHomotopyExtension

theorem timeFirstExtension : WholeExtension.{u} := by
  intro n Y _ f h hcomp
  obtain ⟨H, hH0, hH1⟩ :=
    StableAdams.CubicalRelativeHomotopy.cubeHEPOfRetraction.{u} n (StableAdams.CubicalRelativeHomotopy.directJarRetraction n) Y f
      (h.comp (ContinuousMap.prodSwap : C(Boundary n × I, I × Boundary n)))
      (fun b => (hcomp b).symm)
  refine ⟨H.comp (ContinuousMap.prodSwap : C(I × Q n, Q n × I)), ?_, ?_⟩
  · intro x
    exact hH0 x
  · intro t b
    exact hH1 b t

end StableAdams.CubeBoundaryHomotopyExtension
