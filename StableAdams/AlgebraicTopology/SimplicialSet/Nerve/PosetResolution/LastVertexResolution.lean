module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.LastVertexWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The exact simplex-category last-vertex resolution

For every simplicial set `S`, the last-vertex map `λ_S : N C(S) ⟶ S` (on a chain
`σ₀ → ⋯ → σ_p` it is `β^* σ_p`, `β(i) = α_{ip}(nᵢ)`) is a natural weak equivalence
(`SSetW.IsWeakEquivalence`: geometric realization is a weak homotopy equivalence). For a simplicial
subset `A ⊆ S`, `C(A)` is the full subcategory `OccIn A` of occurrences lying in `A`; the formula
restricts to a map `lastVertexIn A : N C(A) ⟶ A` which is `λ_A` under the identification of
`OccIn A` with the occurrence category of `A`, hence is also a weak equivalence. These
identifications are compatible with two subsets `A₀, A₁` and their (literal) intersection, and the
empty subset has the empty occurrence category.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace LastVertex

open SimplexOccurrence

variable {S : SSet.{u}}

instance isIso_nerveMap_occInToOcc (A : S.Subcomplex) : IsIso (nerveMap (occInToOcc A)) :=
  ⟨⟨nerveMap (occToOccIn A), rfl, rfl⟩⟩

/-- The restricted last-vertex map `N C(A) ⟶ A` is a weak equivalence. -/
theorem isWeakEquivalence_lastVertexIn (A : S.Subcomplex) :
    SSetW.IsWeakEquivalence (lastVertexIn A) := by
  rw [lastVertexIn_eq]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_lastVertex _)

end LastVertex

end StableAdams.ArithmeticFractureSquare
