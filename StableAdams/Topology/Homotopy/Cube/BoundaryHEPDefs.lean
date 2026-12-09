module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.RetractionDefs
import Mathlib.Tactic.TypeStar

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy
noncomputable section
namespace StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension

universe u v

abbrev Boundary (n : ℕ) := ↥(Cube.boundary (Fin n))

def boundaryIncl (n : ℕ) : C(Boundary n, Q n) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def ExtensionFor {K : Type u} {S : Type v} [TopologicalSpace K] [TopologicalSpace S]
    (i : C(S, K)) (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ (f : C(K, Y)) (h : C(S × I, Y)), (∀ s, f (i s) = h (s, 0)) →
    ∃ H : C(K × I, Y), (∀ x, H (x, 0) = f x) ∧
      ∀ s t, H (i s, t) = h (s, t)

def CubeHEP (n : ℕ) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y], ExtensionFor (boundaryIncl n) Y

end StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension
