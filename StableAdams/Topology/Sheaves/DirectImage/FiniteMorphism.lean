module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Topology.Category.TopCat.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.FiniteInjective
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiniteMapGerm
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The map of complex points of a finite algebra map is proper

For a finite `ℂ`-algebra map `φ : A →ₐ[ℂ] B` with `A` of finite type, the induced map of complex points
`AffPt B ⟶ AffPt A` (`comapHom`) is proper: it is continuous and closed, with finite hence compact fibres
(`isClosedMap_comap`, `finite_fibre_comap`).

* `comapHom`, **`isProperMap_comap`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ A]

/-- The map of complex points induced by `φ`, as a map of spaces. -/
def comapHom (φ : A →ₐ[ℂ] B) : TopCat.of (AffPt B) ⟶ TopCat.of (AffPt A) :=
  TopCat.ofHom ⟨AffPt.comap φ, AffPt.continuous_comap φ⟩

/-- **The map of complex points of a finite algebra map is proper.** -/
theorem isProperMap_comap (φ : A →ₐ[ℂ] B) (hfin : (φ : A →+* B).Finite) : IsProperMap (AffPt.comap φ) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨AffPt.continuous_comap φ, isClosedMap_comap φ hfin, fun x => (finite_fibre_comap φ hfin x).isCompact⟩

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ}

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
