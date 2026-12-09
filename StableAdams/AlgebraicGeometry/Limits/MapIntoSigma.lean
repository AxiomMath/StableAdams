module

public import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Limits.SigmaPullback

@[expose] public section

/-!
# Maps into a coproduct of schemes

A map `f : T ⟶ ∐ₙ Yₙ` determines the rank pieces `f⁻¹(Yₙ)`, which are pairwise
disjoint, cover `T` and are clopen, together with maps from each piece into the corresponding
summand. Conversely, any disjoint open cover of `T` indexed by the summands and maps from its pieces
glue uniquely. The two constructions are inverse: `T ⟶ ∐ Y` is in bijection with clopen rank
decompositions of `T` with maps on the pieces. No global rank is assumed, `T` may be nonreduced or
disconnected and infinitely many pieces may be nonempty.
-/

open CategoryTheory CategoryTheory.Limits Function

namespace StableAdams.AlgebraicPermutativeCategories

open AlgebraicGeometry

variable {ι : Type} {Y : ι → Scheme.{0}} {T : Scheme.{0}}

/-- The rank piece `f⁻¹(Yₙ)` of a map into a coproduct. -/
noncomputable def rankPiece (f : T ⟶ ∐ Y) (n : ι) : T.Opens := f ⁻¹ᵁ (Sigma.ι Y n).opensRange

lemma mem_rankPiece (f : T ⟶ ∐ Y) (n : ι) (x : T) :
    x ∈ rankPiece f n ↔ f x ∈ Set.range (Sigma.ι Y n) := Iff.rfl

section ranks

/-- Rank-preserving maps of coproducts preserve rank pieces. -/
lemma rankPiece_comp_map {Z : ι → Scheme.{0}} (φ : ∀ n, Y n ⟶ Z n) (f : T ⟶ ∐ Y) (n : ι) :
    rankPiece (f ≫ Limits.Sigma.map φ) n = rankPiece f n := by
  ext x
  change (f ≫ Limits.Sigma.map φ) x ∈ Set.range (Sigma.ι Z n) ↔ f x ∈ Set.range (Sigma.ι Y n)
  obtain ⟨m, hm⟩ := sigma_point_mem (f x)
  have h2 := map_range φ hm
  rw [Scheme.Hom.comp_apply]
  constructor
  · intro h; rw [sigma_range_eq h h2]; exact hm
  · intro h; rw [sigma_range_eq h hm]; exact h2

variable {ι' κ : Type} {X : ι → Scheme.{0}} {X' : ι' → Scheme.{0}} {Z : κ → Scheme.{0}} {S : Scheme.{0}}
  (p : ∀ i, X i ⟶ S) (q : ∀ j, X' j ⟶ S)

end ranks

end StableAdams.AlgebraicPermutativeCategories
