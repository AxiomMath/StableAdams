module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Locality
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Connectivity
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Properties of the degree-map localization generators

With the definitions of `StableAdams.ArithmeticFractureSquare.SphereDegree`:

> Every `j ∈ J` is a finite relative CW cofibration whose relative cells have dimensions `n+k` and
> `n+k+1`. Its relative cellular complex over `R` is `R --s--> R`, up to the suspension sign, and
> hence is acyclic. Its source and target are connected and simply connected. For any pointed
> `Z`, having the right lifting property against every member of `J` is equivalent to `Z` being
> `S`-local in higher degrees.

## Proved here

* **Generator test** (last sentence), `hasRLPJ_iff_isSLocalHigh`: for every submonoid `S ⊆ ℤ` and
  every pointed space `(Z, z₀)` (any universe), `HasRLPJ S z₀ ↔ SphereDegree.IsSLocalHigh S z₀`,
  where `HasRLPJ S z₀` says that every pointed map `A_j → Z` extends along `J S j` for every
  `j ∈ J` (the right lifting property of `Z → *`). Route: adjunction,
  restriction fibration, disk criterion, cylinder retraction, pinch-fold multiplier at every
  component.
* **Connectivity** (third sentence, partly): the source and target of every `j ∈ J` are path
  connected, hence connected (`generator_source_connected`, `generator_target_connected`), and the
  target is simply connected (`generator_target_simplyConnected`, via `B ∧ I^k₊ ≃ B ≃ S^n` and
  `S^n ≅ D^n/∂D^n`).

## Not proved here

* simple connectivity of the source: `∀ j : SphereDegree.JIdx S,
  SimplyConnectedSpace (SphereDegree.JIdx.A.{u} j)`, i.e.
  `SimplyConnectedSpace (SphereDegree.jSource.{u} s n k)` for `n ≥ 2`;
* the finite relative CW structure of `J S j` with relative cells exactly in dimensions `n+k` and
  `n+k+1` (first sentence), and its relative cellular chain complex over `R` being
  `R --(±s)--> R` (second sentence).
-/

open Topology

universe u x

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open SphereDegree

/-- **Generator test.** For any pointed space `Z`, having the
right lifting property against every member of `J` is equivalent to `Z` being `S`-local in higher
degrees. -/
theorem generator_rlp_iff_isSLocalHigh (S : Submonoid ℤ) {Z : Type x} [TopologicalSpace Z]
    (z₀ : Z) :
    (∀ j : JIdx S, ∀ a : C(JIdx.A.{u} j, Z), a (JIdx.aBase.{u} j) = z₀ →
      ∃ e : C(JIdx.Bj.{u} j, Z), e.comp (J.{u} S j) = a) ↔ IsSLocalHigh S z₀ :=
  hasRLPJ_iff_isSLocalHigh.{u} S z₀

/-- **Connectivity of sources.** The source of every
`j ∈ J` is path connected and connected. -/
theorem generator_source_connected (S : Submonoid ℤ) (j : JIdx S) :
    PathConnectedSpace (JIdx.A.{u} j) ∧ ConnectedSpace (JIdx.A.{u} j) :=
  ⟨inferInstance, inferInstance⟩

/-- **Connectivity of targets.** The target of every
`j ∈ J` is path connected and connected. -/
theorem generator_target_connected (S : Submonoid ℤ) (j : JIdx S) :
    PathConnectedSpace (JIdx.Bj.{u} j) ∧ ConnectedSpace (JIdx.Bj.{u} j) :=
  ⟨inferInstance, inferInstance⟩

/-- **Simple connectivity of targets.** The target
`B_{s,n} ∧ I^k₊` of every `j ∈ J` is simply connected. -/
theorem generator_target_simplyConnected (S : Submonoid ℤ) (j : JIdx S) :
    SimplyConnectedSpace (JIdx.Bj.{u} j) :=
  simplyConnectedSpace_jTarget.{u} (j.s : ℤ) j.n j.k j.two_le

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
