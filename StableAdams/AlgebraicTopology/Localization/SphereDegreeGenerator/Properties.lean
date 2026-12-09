module

public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Basic
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.LocalityAndConnectivity
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Differential
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularShape
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Properties of the degree-map localization generators

With the definitions of `StableAdams.ArithmeticFractureSquare.SphereDegree`:

> Every `j ∈ J` is a finite relative CW cofibration whose relative cells have dimensions `n+k` and
> `n+k+1`. Its relative cellular complex over `R` is `R --s--> R`, up to the suspension sign, and
> hence is acyclic. Its source and target are connected and simply connected. For any pointed
> `Z`, having the right lifting property against every member of `J` is equivalent to `Z` being
> `S`-local in higher degrees.

`sphere_degree_generator_properties` states all clauses, for every submonoid `S ⊆ ℤ`:

1. every `j ∈ J` carries a categorical relative CW structure (`TopCat.RelativeCWComplex`) with
   finitely many cells, exactly one in each of the dimensions `n + k`, `n + k + 1` and none
   elsewhere, and is a closed embedding with the homotopy extension property;
2. for every commutative ring `R : Type`, the relative cellular complex `jCellular` of `j` over
   `R` (Tau Ceti's cellular complex of that structure) vanishes outside degrees `n + k`,
   `n + k + 1`, is free of rank one there (`jCellularIso₁`, `jCellularIso₂`, cell classes), and its
   differential is multiplication by `ε s`, `ε = ±1` (`JCellularDifferentialIsDegree`); it is
   acyclic whenever the members of `S` are units of `R`, in particular for
   `R = S⁻¹ℤ` (`LocalizationCalculus.R S`);
3. the source and target of every `j` are connected and simply connected;
4. for every pointed `Z` (any universe), the right lifting property against every member of `J`
   is equivalent to `S`-locality in higher degrees.
-/

open Topology CategoryTheory Limits StableAdams.ArithmeticFractureSquare.Telescope

universe u w x

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open SphereDegree

theorem isUnit_intCast_localization (S : Submonoid ℤ) {s : ℤ} (hs : s ∈ S) :
    IsUnit ((s : ℤ) : LocalizationCalculus.R S) := by
  have := IsLocalization.map_units (LocalizationCalculus.R S) (⟨s, hs⟩ : S)
  simpa using this

/-- Properties of the degree-map localization generators (all clauses). -/
theorem sphere_degree_generator_properties (S : Submonoid ℤ) :
    (∀ j : JIdx S,
      (∃ c : TopCat.RelativeCWComplex.{0} (TopCat.ofHom (J.{u} S j)), Finite c.Cells ∧
        (∀ (m : ℕ) (hm : ¬ IsMax m), m ≠ j.n + j.k → m ≠ j.n + j.k + 1 →
          IsEmpty (c.attachCells m hm).ι) ∧
        Nonempty ((c.attachCells (j.n + j.k) (not_isMax _)).ι ≃ Unit) ∧
        Nonempty ((c.attachCells (j.n + j.k + 1) (not_isMax _)).ι ≃ Unit)) ∧
      IsClosedEmbedding (J.{u} S j) ∧ HasHEP.{w} (J.{u} S j)) ∧
    (∀ (j : JIdx S) (R : Type) [CommRing R],
      ((∀ m, m ≠ j.n + j.k → m ≠ j.n + j.k + 1 →
          IsZero ((jCellular.{u} (j.s : ℤ) j.n j.k R).X m)) ∧
        Nonempty ((jCellular.{u} (j.s : ℤ) j.n j.k R).X (j.n + j.k) ≅ ModuleCat.of R R) ∧
        Nonempty ((jCellular.{u} (j.s : ℤ) j.n j.k R).X (j.n + j.k + 1) ≅ ModuleCat.of R R)) ∧
      JCellularDifferentialIsDegree.{u} (j.s : ℤ) j.n j.k R ∧
      ((∀ s ∈ S, IsUnit ((s : ℤ) : R)) →
        ∀ m, IsZero ((jCellular.{u} (j.s : ℤ) j.n j.k R).homology m))) ∧
    (∀ (j : JIdx S) (m : ℕ),
      IsZero ((jCellular.{u} (j.s : ℤ) j.n j.k (LocalizationCalculus.R S)).homology m)) ∧
    (∀ j : JIdx S, (ConnectedSpace (JIdx.A.{u} j) ∧ SimplyConnectedSpace (JIdx.A.{u} j)) ∧
      (ConnectedSpace (JIdx.Bj.{u} j) ∧ SimplyConnectedSpace (JIdx.Bj.{u} j))) ∧
    (∀ {Z : Type x} [TopologicalSpace Z] (z₀ : Z),
      (∀ j : JIdx S, ∀ a : C(JIdx.A.{u} j, Z), a (JIdx.aBase.{u} j) = z₀ →
        ∃ e : C(JIdx.Bj.{u} j, Z), e.comp (J.{u} S j) = a) ↔ IsSLocalHigh S z₀) := by
  have hdeg : ∀ (j : JIdx S) (R : Type) [CommRing R],
      JCellularDifferentialIsDegree.{u} (j.s : ℤ) j.n j.k R := fun j R _ =>
    jCellular_differential_isDegree.{u} (j.s : ℤ) j.n j.k R (by have := j.two_le; omega)
  refine ⟨fun j => ⟨generator_relCW.{u} S j, generator_cofibration.{u, w} S j⟩,
    fun j R _ => ⟨generator_cellular_shape.{u} S j R, hdeg j R, fun hS =>
      jCellular_acyclic_of_degree.{u} _ _ _ R (hdeg j R) (hS _ j.s.2)⟩,
    fun j => jCellular_acyclic_of_degree.{u} _ _ _ _ (hdeg j _)
      (isUnit_intCast_localization S j.s.2),
    generator_source_target_connected_simplyConnected.{u} S,
    fun z₀ => generator_rlp_iff_isSLocalHigh.{u, x} S z₀⟩

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
