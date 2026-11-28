module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.GradedHomology.BaseNaturality
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChainsNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the first-page identification in twisted chains

For a commutative square `φ ≫ p' = p ≫ g` of simplicial sets:

* `twistedMapX_eq_baseMapSum`: the map of twisted chains `twistedMapX` induced by `φ` is the map
  `baseMapSum` of the graded homology naturality;
* `gradedHomologyEquiv_naturality_twisted`: for Kan fibrations `p`, `p'`, the identifications
  `gradedHomologyEquiv` carry the map induced by `φ` on `H_{a+b}(F_a/F_{a-1})` to `twistedMapX`.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable (R : Type u) [CommRing R]

section Natural

variable {X Y X' Y' : SSet.{u}} (p : X ⟶ Y) (p' : X' ⟶ Y') (φ : X ⟶ X') (g : Y ⟶ Y')
  (w : φ ≫ p' = p ≫ g)

open Classical in
/-- The map of twisted chains is the map `baseMapSum` of the graded homology naturality. -/
theorem twistedMapX_eq_baseMapSum (a b : ℕ) :
    twistedMapX R b p p' φ g w a = baseMapSum R p p' φ g w (a := a) b := by
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hnd : g.app _ σ.1 ∈ Y'.nonDegenerate a
  · rw [baseMapSum_lof_of_nonDegenerate R p p' φ g w b σ h hnd, twistedMapX,
      DirectSum.toModule_lof, LinearMap.comp_apply, gen_of_mem R b p' _ hnd]
    rfl
  · rw [baseMapSum_lof_of_degenerate R p p' φ g w b σ h hnd, twistedMapX, DirectSum.toModule_lof,
      LinearMap.comp_apply, gen_of_notMem R b p' _ hnd]
    rfl

variable [Fibration p] [Fibration p']

/-- **The first-page identification is natural**: it carries the map induced by `φ` on
`H_{a+b}(F_a/F_{a-1})` to the map of twisted chains. -/
theorem gradedHomologyEquiv_naturality_twisted (a b : ℕ) :
    (gradedHomologyEquiv p' R a b).toLinearMap ∘ₗ baseGrHomologyMap R p p' φ g w a (a + b) =
      twistedMapX R b p p' φ g w a ∘ₗ (gradedHomologyEquiv p R a b).toLinearMap := by
  rw [twistedMapX_eq_baseMapSum]
  exact gradedHomologyEquiv_naturality_base R p p' φ g w b

end Natural

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
