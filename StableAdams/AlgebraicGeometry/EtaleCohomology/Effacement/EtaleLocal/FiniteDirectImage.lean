/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.HypersurfaceComplement
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Category.TopCat.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coordinate maps to `ℂ^m` as maps of spaces

* `polyHMap`: the homeomorphism `polyH : AffPt ℂ[x] ≃ₜ ℂ^m` as a map of spaces;
* `coordHom G`: for `G : ℂ[x] → A`, the coordinate map `coordMap G : AffPt A → ℂ^m` as a map of
  spaces.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
 StableAdams.AlgebraicPermutativeCategories
 StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A)

/-- `polyH` as a map of spaces. -/
abbrev polyHMap : TopCat.of (AffPt (MvPolynomial (Fin m) ℂ)) ⟶ TopCat.of (Fin m → ℂ) :=
  TopCat.ofHom ⟨polyH m, (polyH m).continuous⟩

/-- The coordinate map of `G` as a map of spaces. -/
abbrev coordHom : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ) :=
  TopCat.ofHom ⟨AffPt.coordMap G, StableAdams.AlgebraicPermutativeCategories.HigherKilling.continuous_coordMap⟩

variable {p : ℕ} [Fact p.Prime]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
