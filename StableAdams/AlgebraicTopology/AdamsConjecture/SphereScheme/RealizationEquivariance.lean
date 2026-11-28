module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.RealizationHomeomorph
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellNaturality
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the realization homeomorphism

On the point-space model `sphereModel (n + 1) G` of `𝒮^{n+1}`, the realization homeomorphism
`realHomeo` is natural in continuous maps of label spaces `G → H` (in particular continuous group
homomorphisms), the induced map on `X_{n+1}` being `smashLabelMap` (`realHomeo_natural`, through
`suspCoord_compLab`). Generic support: `collapse` commutes with per-coordinate maps and with
reindexing along a permutation (`collapse_map_pi`, `collapse_perm`).
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.ArithmeticFractureSquare.SuspensionSmash unitInterval

universe u

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.SphereReal

/-! ### Per-coordinate label maps and permutations commute with the simplicial operators -/

section Generic

variable {ι : Type*} {C D : Type*}

/-- Generic support: `collapse` commutes with per-coordinate maps. -/
theorem collapse_map_pi (ψ : ι → C → D) (f : ι → PUnit.{u+1} ⊕ C) :
    collapse (fun k => Sum.map id (ψ k) (f k)) =
      Sum.map id (fun c k => ψ k (c k)) (collapse f) := by
  rcases exists_eq_inr_or (f := f) with ⟨c, rfl⟩ | ⟨k, hk⟩
  · simp only [Sum.map_inr]
    rw [collapse_inr, collapse_inr]
    rfl
  · rw [collapse_of_inl k ⟨⟩ hk, collapse_of_inl k ⟨⟩ (by rw [hk]; rfl)]
    rfl

/-- Generic support: `collapse` commutes with reindexing along a permutation. -/
theorem collapse_perm (τ : Equiv.Perm ι) (f : ι → PUnit.{u+1} ⊕ C) :
    collapse (fun k => f (τ⁻¹ k)) = Sum.map id (fun c k => c (τ⁻¹ k)) (collapse f) := by
  rcases exists_eq_inr_or (f := f) with ⟨c, rfl⟩ | ⟨k, hk⟩
  · rw [collapse_inr (fun k => c (τ⁻¹ k)), collapse_inr]
    rfl
  · rw [collapse_of_inl k ⟨⟩ hk, collapse_of_inl (τ k) ⟨⟩ (by simp [hk])]
    rfl

end Generic

/-! ### Naturality -/

section Equivariance

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] (n : ℕ)

theorem suspCoord_compLab {H : Type u} [TopologicalSpace H] [Group H] {x : SimplexCategory}
    (φ : G → H) (c : Comp G x) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} x) :
    suspCoord (compLab φ c) t = suspLabelMap φ (suspCoord c t) := by
  rcases c with p | ⟨m, g⟩
  · exact (suspLabelMap_vPlus φ).symm
  · rfl

/-- **Naturality** in continuous maps of label spaces (in particular continuous group
homomorphisms): `|φ_*| = φ_*` on `X_{n+1}`. -/
theorem realHomeo_natural {H : Type u} [TopologicalSpace H] [Group H] [LocallyCompactSpace H]
    [T2Space H] (φ : TopCat.of G ⟶ TopCat.of H) (p : SphReal G n) :
    realHomeo H n (StableAdams.SimplicialSpaceRealization.map ((sphereModel (n + 1)).map φ) p) =
      smashLabelMap (n + 1) (⇑φ.hom) (realHomeo G n p) := by
  obtain ⟨x, z, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective p
  rw [StableAdams.SimplicialSpaceRealization.map_mk, realHomeo_mk, realHomeo_mk]
  rcases z with q | f
  · exact (smashLabelMap_base (n + 1) _).symm
  · change Smash.mk _ _ (n + 1) (KPi.ofPi _ (n + 1) fun j => suspCoord (compLab φ.hom (f j)) t) =
      smashLabelMap (n + 1) (⇑φ.hom)
        (Smash.mk _ _ (n + 1) (KPi.ofPi _ (n + 1) fun j => suspCoord (f j) t))
    rw [smashLabelMap_mk]
    congr 1
    funext j
    exact suspCoord_compLab φ.hom (f j) t

end Equivariance

end StableAdams.ArithmeticFractureSquare.SphereReal

end
