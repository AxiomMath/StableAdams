module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Orbit quotients of compactly generated spaces

`OrbitQuot G` is the orbit quotient `X/G` of a space `X` by an action of a finite group `G`, with
the quotient topology. If `X` is compactly generated, so is `X/G`.
-/

open Topology Set StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.CGWHCalc

variable {X : Type u} [TopologicalSpace X]

section Orbit

variable (G : Type) [Group G] [Finite G] [MulAction G X]

/-- The orbit quotient `X/G`. -/
abbrev OrbitQuot : Type u := Quotient (MulAction.orbitRel G X)

variable [UCompactlyGeneratedSpace.{u} X]

instance : IsGeneratedBy tests.{u} X := isGeneratedBy_of_uCompactlyGeneratedSpace X

instance : UCompactlyGeneratedSpace.{u} (OrbitQuot (X := X) G) :=
  (isGeneratedBy_iff_uCompactlyGeneratedSpace _).1 inferInstance

end Orbit

end StableAdams.GammaSpaceHomotopyTheory.OrderedCubicalCone.CGWHCalc
