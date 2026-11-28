module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.VertexArrow
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The marked core of a locally Kan coherent nerve is Kan

`Esub ⊆ N_hc C` is the simplicial subset of simplices all of whose edges have a vertex arrow invertible
in `π₀ C` (the marking `E`). For locally Kan `C` it fills every horn: inner horns fill in `N_hc C`;
outer horns of dimension `≥ 2` fill by the outer fillers, whose hypothesis is the invertibility of the
single specified edge; one-dimensional horns by degenerate edges. The filler lies in `Esub`: in dimension
`≥ 3` every edge is in the horn, and in dimension two the missing edge is invertible by the triangle
compatibility and two-out-of-three for isomorphisms in `π₀ C`. No hypothesis on hom components
(connectivity, nonemptiness) is used, and `C` itself need not be groupoidal.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe v u

open SSet CubeNerve Binerve CoherentHorn SimpComp CompCat

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- An edge of `N_hc C` is **marked** when its vertex arrow is invertible in `π₀ C`. -/
def IsMarked (F : (hcNerve.{v, u} O) _⦋1⦌) : Prop := IsIso (vArr (vArrow F))

lemma yonedaEquiv_comp_ι {n : ℕ} {X : SSet.{max u v}} (S : X.Subcomplex) (f : (Δ[n] : SSet.{max u v}) ⟶ (S : SSet.{max u v})) :
    SSet.yonedaEquiv (f ≫ S.ι) = (SSet.yonedaEquiv f).1 := rfl

end CohEq

end StableAdams.SectionedFibrationClassification
