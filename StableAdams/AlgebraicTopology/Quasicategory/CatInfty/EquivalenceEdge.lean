module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.LowDimensionalSimplices
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivalences in `Cat_∞` are the categorical equivalences

For an ordinary arrow `f : E ⟶ F` of quasicategories, its edge in `Cat_∞ = N_hc(QCatObj)` is an
equivalence edge (invertible in `h₂ Cat_∞`) iff `f` has an inverse functor up to natural equivalence.
Forward: the two inverse triangles of the nerve give, through their long cube edges, equalities of
components of the Kan hom objects. Backward: an edge of `𝒞(E, E)` from the identity to `g ∘ f`
(components of a Kan complex are joined by edges) is the long cube edge of a triangle with edges
`f`, `g`, `1`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.SectionedFibrationClassification

namespace QCatEnr

universe u

open SSet CubeNerve Binerve QCat

/-- The component category of the core enrichment. -/
abbrev P : Type (u + 1) := SimpComp.Pi0Cat QCatObj.{u}

/-- The `i`-th face of a coherent triangle. -/
noncomputable abbrev face (i : Fin 3) (σ : Smp.{u} 2) : Smp.{u} 1 :=
  (SimplicialThickening.functor (SimplexCategory.δ i).toOrderHom.uliftMap).comp SSet.{u} σ

end QCatEnr

end StableAdams.SectionedFibrationClassification
