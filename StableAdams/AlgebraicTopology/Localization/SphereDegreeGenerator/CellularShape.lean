module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.LocalityAndConnectivity
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected

@[expose] public section

/-!
# The cellular shape of the degree-map localization generators

With the definitions of `StableAdams.ArithmeticFractureSquare.SphereDegree`:

> Every `j ∈ J` is a finite relative CW cofibration whose relative cells have dimensions `n+k` and
> `n+k+1`. Its relative cellular complex over `R` is `R --s--> R`, up to the suspension sign, and
> hence is acyclic. Its source and target are connected and simply connected. For any pointed
> `Z`, having the right lifting property against every member of `J` is equivalent to `Z` being
> `S`-local in higher degrees.

## Proved (whole clauses)

* first sentence: `generator_relCW` (a categorical `TopCat.RelativeCWComplex` structure on
  `TopCat.ofHom (J S j)` with finitely many cells, none outside stages `n + k` and `n + k + 1`,
  exactly one at each of these two stages) and `generator_cofibration` (closed embedding with the
  HEP into every universe);
* third sentence: `generator_source_connected`, `generator_target_connected`,
  `generator_source_simplyConnected`, `generator_target_simplyConnected`;
* last sentence: `generator_rlp_iff_isSLocalHigh`.

## Proved (parts of the second sentence)

For the relative cellular chain complex `jCellular s n k R` of the structure above (Tau Ceti's
cellular complex, `R : Type` a commutative ring):

* `generator_cellular_shape`: the chain groups are zero outside degrees `n + k` and `n + k + 1`
  and are `≅ R` in these two degrees; its homology is the relative singular homology of
  `(B ∧ I^k₊, range j)` (`jCellularHomologyIso`);
* `jCellular_acyclic_of_isIso`, `jCellular_acyclic_of_degree`: acyclicity follows once the
  differential is multiplication by `±s` with `s` a unit of `R`.

## Not proved here

`JCellularDifferentialIsDegree s n k R`: the differential `C_{n+k+1} → C_{n+k}` is
multiplication by `ε s`, `ε = ±1`, under the rank-one identifications.
-/

open Topology

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open SphereDegree

/-- **Simple connectivity of sources.** The source of every
`j ∈ J` is simply connected. -/
theorem generator_source_simplyConnected (S : Submonoid ℤ) (j : JIdx S) :
    SimplyConnectedSpace (JIdx.A.{u} j) :=
  simplyConnectedSpace_jSource.{u} (j.s : ℤ) j.n j.k j.two_le

/-- The source and target of every
`j ∈ J` are connected and simply connected. -/
theorem generator_source_target_connected_simplyConnected (S : Submonoid ℤ) (j : JIdx S) :
    (ConnectedSpace (JIdx.A.{u} j) ∧ SimplyConnectedSpace (JIdx.A.{u} j)) ∧
      (ConnectedSpace (JIdx.Bj.{u} j) ∧ SimplyConnectedSpace (JIdx.Bj.{u} j)) :=
  ⟨⟨(generator_source_connected.{u} S j).2, generator_source_simplyConnected.{u} S j⟩,
    ⟨(generator_target_connected.{u} S j).2, generator_target_simplyConnected.{u} S j⟩⟩

/-- **Shape of the cellular complex.**
The relative cellular chain complex of `j_{s,n,k}` over `R` vanishes outside degrees `n + k` and
`n + k + 1`, and is free of rank one in these two degrees. -/
theorem generator_cellular_shape (S : Submonoid ℤ) (j : JIdx S) (R : Type) [CommRing R] :
    (∀ m, m ≠ j.n + j.k → m ≠ j.n + j.k + 1 →
      CategoryTheory.Limits.IsZero ((jCellular.{u} (j.s : ℤ) j.n j.k R).X m)) ∧
    Nonempty ((jCellular.{u} (j.s : ℤ) j.n j.k R).X (j.n + j.k) ≅ ModuleCat.of R R) ∧
    Nonempty ((jCellular.{u} (j.s : ℤ) j.n j.k R).X (j.n + j.k + 1) ≅ ModuleCat.of R R) :=
  ⟨fun _ h₁ h₂ => isZero_jCellular_X.{u} _ _ _ R h₁ h₂, ⟨jCellularIso₁.{u} _ _ _ R⟩,
    ⟨jCellularIso₂.{u} _ _ _ R⟩⟩

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
