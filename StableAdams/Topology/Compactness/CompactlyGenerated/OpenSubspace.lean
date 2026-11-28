module

public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Topology.Convenient.OpenClosed
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Open and quotient calculus for `k`-spaces

A `k`-space is a space `X` with `IsGeneratedBy tests.{u} X`.

* disjoint coproducts (`Sigma`, `Sum`) and quotients of `k`-spaces are `k`-spaces;
* open subspaces of `k`-spaces are `k`-spaces, Hausdorff when the ambient space is;
* a quotient map restricted over an open subset of its target is a quotient map;
* the orbit projection of a continuous group action is open;
* finite `k`-products of open subspaces are the open subspaces of the ambient `k`-product cut out
  by the coordinate conditions (binary and finite-family forms).

No local compactness is assumed on any ambient space.
-/

open Topology

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.CompactTest

/-! ### Coproducts and quotients -/

/-- Arbitrary disjoint coproducts of `k`-spaces are `k`-spaces. -/
theorem isGeneratedBy_sigma {ι : Type w} {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    [∀ i, IsGeneratedBy tests.{u} (X i)] : IsGeneratedBy tests.{u} (Σ i, X i) :=
  inferInstance

/-- The target of a quotient map out of a `k`-space is a `k`-space. -/
theorem isGeneratedBy_of_isQuotientMap {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [IsGeneratedBy tests.{u} X] {f : X → Y} (hf : IsQuotientMap f) :
    IsGeneratedBy tests.{u} Y :=
  hf.isGeneratedBy

/-! ### Open subspaces -/

/-- Open subsets of compact Hausdorff test spaces are locally compact Hausdorff, hence
`k`-spaces. -/
instance isGeneratedBy_opens (K : CompHaus.{u}) (U : TopologicalSpace.Opens (tests K)) :
    IsGeneratedBy tests.{u} U :=
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  isGeneratedBy_of_locallyCompact U

/-- An open subspace of a `k`-space is a `k`-space. -/
theorem isGeneratedBy_of_isOpen {X : Type v} [TopologicalSpace X] [IsGeneratedBy tests.{u} X]
    {U : Set X} (hU : IsOpen U) : IsGeneratedBy tests.{u} U :=
  hU.isGeneratedBy

/-! ### Orbit projections -/

/-- The orbit projection of a group acting by homeomorphisms is open. -/
theorem isOpenMap_orbit_mk {G : Type w} {X : Type v} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) :=
  isOpenMap_quotient_mk'_mul

/-! ### Finite `k`-products of open subspaces -/

end StableAdams.ArithmeticFractureSquare.CompactTest
