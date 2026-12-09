module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.AnodyneNormalized
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Cylinder
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two ends of a cylinder agree on normalized homology

For a simplicial set `K`, both end inclusions `ι₀, ι₁ : K ⟶ K ⊗ Δ[1]` are isomorphisms on normalized
homology (`isIso_nH_ι₀`, `isIso_nH_ι₁`) and induce the same map (`nH_ι₀_eq_nH_ι₁`). Hence the two
ends of a prism `L : K ⊗ Δ[1] ⟶ Z` induce the same map on normalized homology (`nH_ι₀_comp_eq`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport.CycleLift

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable (R : Type u) [CommRing R] (n : ℕ)

/-! ### The two ends of a cylinder agree on normalized homology -/

instance isIso_nH_ι₀ (K : SSet.{u}) : IsIso (nH R n (ι₀ : K ⟶ K ⊗ Δ[1])) := by
  have := quasiIso_normalizedChainComplexMap_of_anodyneExtensions_direct R _
    (anodyneExtensions_ι₀ K)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

instance isIso_nH_ι₁ (K : SSet.{u}) : IsIso (nH R n (ι₁ : K ⟶ K ⊗ Δ[1])) := by
  have := quasiIso_normalizedChainComplexMap_of_anodyneExtensions_direct R _
    (anodyneExtensions_ι₁ K)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- Both ends are sections of the projection, which is a homology isomorphism. -/
lemma nH_ι₀_eq_nH_ι₁ (K : SSet.{u}) : nH R n (ι₀ : K ⟶ K ⊗ Δ[1]) = nH R n ι₁ := by
  have h₀ : nH R n (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ nH R n (fst K Δ[1]) = 𝟙 _ := by
    rw [← nH_comp, ι₀_fst, nH_id]
  have h₁ : nH R n (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ nH R n (fst K Δ[1]) = 𝟙 _ := by
    rw [← nH_comp, ι₁_fst, nH_id]
  have : IsIso (nH R n (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ nH R n (fst K Δ[1])) := by
    rw [h₀]; infer_instance
  have : IsIso (nH R n (fst K Δ[1])) := IsIso.of_isIso_comp_left (nH R n ι₀) _
  rw [← cancel_mono (nH R n (fst K Δ[1])), h₀, h₁]

/-- The two ends of a prism `L : K ⊗ Δ[1] ⟶ Z` induce the same map on normalized homology. -/
lemma nH_ι₀_comp_eq {K Z : SSet.{u}} (L : K ⊗ Δ[1] ⟶ Z) :
    nH R n (ι₀ ≫ L) = nH R n (ι₁ ≫ L) := by
  rw [nH_comp, nH_comp, nH_ι₀_eq_nH_ι₁]

variable {E B : TopCat.{u}} (p : E ⟶ B) [Fibration (TopCat.toSSet.map p)]
  (γ : C(I, B)) {x y : B} (hx : γ 0 = x) (hy : γ 1 = y)

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport.CycleLift
