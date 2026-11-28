module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

@[expose] public section

/-!
# Lifting against monomorphisms into finite-dimensional simplicial sets

If `i : A ⟶ Y` is a monomorphism and every nondegenerate simplex of `Y` has dimension `≤ D`
(`Y.HasDimensionLE D`), then a map `p` with the right lifting property against the boundary
inclusions `∂Δ[d] ⟶ Δ[d]` for all `d ≤ D` has the right lifting property against `i`
(`hasLiftingProperty_of_mono_of_hasDimensionLE`): `i` is a relative cell complex whose cells are
boundary inclusions of dimension `≤ D` (Mathlib's `SSet.relativeCellComplexOfMono`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet

/-- **Cellular lifting with a dimension bound.** -/
theorem hasLiftingProperty_of_mono_of_hasDimensionLE {A Y E B : SSet.{u}} (i : A ⟶ Y) [Mono i]
    (D : ℕ) [Y.HasDimensionLE D] (p : E ⟶ B)
    (hp : ∀ d ≤ D, HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty i p := by
  let W : MorphismProperty SSet.{u} :=
    MorphismProperty.ofHoms (fun d : {d : ℕ // d ≤ D} =>
      (∂Δ[d.1] : (Δ[d.1] : SSet.{u}).Subcomplex).ι)
  have hc : ∀ s : (relativeCellComplexOfMono i).Cells,
      W ((fun (n : ℕ) (_ : Unit) ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) s.j s.i) := by
    intro s
    have hs : s.j ≤ D := Y.dim_le_of_nonDegenerate ⟨s.k.simplex, s.k.nonDegenerate⟩ D
    exact MorphismProperty.ofHoms.mk (⟨s.j, hs⟩ : {d : ℕ // d ≤ D})
  have h := ((relativeCellComplexOfMono i).transfiniteCompositionOfShape' hc).mem
  have hW : W.rlp p := by
    rintro _ _ _ ⟨d⟩
    exact hp d.1 d.2
  exact W.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ i h p hW

end StableAdams.ArithmeticFractureSquare.BKCompleteness
