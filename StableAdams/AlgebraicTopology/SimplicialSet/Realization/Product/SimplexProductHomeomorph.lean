module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.SimplexProduct
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.SimplexBoundary
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of a product of simplices

For `p q : ℕ`, the map induced by the two projections,
`L_b(Δ[p] × Δ[q]) → Δᵖ × Δ^q` (`L_b = SSet.toTop`, `Δⁿ` the coordinate
simplex), is a homeomorphism (**`ordProdHomeo`**, `ordProdHomeo_apply`).
It is natural for every ordinal map in either factor (**`ordProdHomeo_natural`**).

This assembles the triangulation `StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.prismHomeo` (whose components
are the realizations of the two projections) with the coordinate identification
`|Δ[n]| ≅ Δⁿ` (`deltaHomeo`); only the finite representable factors are asserted.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology

universe u

namespace StableAdams.SimplicialSpaceRealization

open StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ChainCoupling

/-- **`L_b(Δ[p] × Δ[q]) ≃ₜ Δᵖ × Δ^q`**, induced by the two projections. -/
def ordProdHomeo (p q : ℕ) :
    |(Δ[p] ⊗ Δ[q] : SSet.{u})| ≃ₜ Δ.{u} (SimplexCategory.mk p) × Δ.{u} (SimplexCategory.mk q) :=
  (prismHomeo.{u} p q).trans ((deltaHomeo.{u} p).symm.prodCongr (deltaHomeo.{u} q).symm)

/-- The map is induced by the realizations of the two projections. -/
theorem ordProdHomeo_apply (p q : ℕ) (z : |(Δ[p] ⊗ Δ[q] : SSet.{u})|) :
    ordProdHomeo p q z = ((deltaHomeo p).symm (SSet.toTop.map (fst _ _) z),
      (deltaHomeo q).symm (SSet.toTop.map (snd _ _) z)) := rfl

theorem deltaHomeo_symm_stdSimplexHomeo (d : ℕ) (x : stdSimplex ℝ (Fin (d + 1))) :
    (deltaHomeo.{u} d).symm (stdSimplexHomeo.{u} d x) =
      ((SimplexCategory.toTopSet ⦋d⦌).symm x : Δ.{u} (SimplexCategory.mk d)) :=
  (Homeomorph.symm_apply_eq _).2 (deltaHomeo_up d x).symm

/-- Naturality of the coordinate homeomorphism `|Δ[n]| ≅ Δⁿ`. -/
theorem deltaHomeo_symm_natural {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (w : |(Δ[m] : SSet.{u})|) :
    (deltaHomeo.{u} n).symm (SSet.toTop.map (SSet.stdSimplex.map α) w) =
      simplexMap α ((deltaHomeo.{u} m).symm w) := by
  have := ConcreteCategory.congr_hom (SSet.toTopSimplex.{u}.hom.naturality α) w
  exact this

/-- **Naturality for ordinal maps in both factors.** -/
theorem ordProdHomeo_natural {p p' q q' : ℕ} (α : SimplexCategory.mk p ⟶ SimplexCategory.mk p')
    (β : SimplexCategory.mk q ⟶ SimplexCategory.mk q') (z : |(Δ[p] ⊗ Δ[q] : SSet.{u})|) :
    ordProdHomeo p' q' (SSet.toTop.map (SSet.stdSimplex.map α ⊗ₘ SSet.stdSimplex.map β) z) =
      (simplexMap α (ordProdHomeo p q z).1, simplexMap β (ordProdHomeo p q z).2) := by
  rw [ordProdHomeo_apply, ordProdHomeo_apply]
  congr 1
  · rw [← deltaHomeo_symm_natural]
    congr 1
    change (SSet.toTop.map _ ≫ SSet.toTop.map _) z = (SSet.toTop.map _ ≫ SSet.toTop.map _) z
    rw [← Functor.map_comp, ← Functor.map_comp, tensorHom_fst]
  · rw [← deltaHomeo_symm_natural]
    congr 1
    change (SSet.toTop.map _ ≫ SSet.toTop.map _) z = (SSet.toTop.map _ ≫ SSet.toTop.map _) z
    rw [← Functor.map_comp, ← Functor.map_comp, tensorHom_snd]

end StableAdams.SimplicialSpaceRealization
