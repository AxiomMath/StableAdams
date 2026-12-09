module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.Basic

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy

namespace StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

abbrev Q (n : ℕ) := Fin n → I
abbrev Jar (n : ℕ) := ↥(Cube.boundaryJar (n + 1))

structure JarRetraction (n : ℕ) where
  retract : C(Q (n + 1), Jar n)
  fixes : ∀ (y : Q (n + 1)) (_hy : y ∈ Cube.boundaryJar (n + 1)),
    (retract y).val = y


end StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension
