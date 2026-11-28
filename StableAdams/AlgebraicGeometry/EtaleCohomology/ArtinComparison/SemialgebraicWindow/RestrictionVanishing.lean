module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.SubcomplexNeighborhood
public import StableAdams.Geometry.RealAlgebraic.Triangulation.BarycentricSubdivision
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.RealAlgebraic.Triangulation.TriangulatedBase
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fullness of marked subcomplexes after subdivision; vanishing along homeomorphisms

After one barycentric subdivision, a downward closed set `B` of faces becomes *full*: a point of `|sd L|` maps into
`⋃_{σ ∈ B} σ̄` iff its support (a chain of faces) consists of members of `B` (its top member lies in `B` and `B` is
downward closed). So `|B|` is the vertex-marked set of `sd L` for the marked vertices `B`.

* `markedVerts`, **`mem_markedSd_iff`**: fullness after subdivision;
* `restrict_zero_homeo`, `restrict_zero_homeo'`: vanishing transports along homeomorphisms in both
  directions, with the actual inclusion equation.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.ConnectiveComplexKTheory.SingularLocal StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- The marked vertices of the subdivision: the faces in `B`. -/
def markedVerts (L : OSC) (B : Set (Finset L.V)) : Finset L.sd.V := by
  classical exact Finset.univ.filter fun σ : L.Fc => σ.1 ∈ B

/-- **Fullness after subdivision.** -/
theorem mem_markedSd_iff (L : OSC) (B : Set (Finset L.V))
    (hdown : ∀ σ ∈ B, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ B) {u : L.Fc → ℝ} (hu : u ∈ L.sd.real) :
    u ∈ markedSet L.sd (markedVerts L B) ↔ L.beta u ∈ ⋃ σ ∈ B, L.closedSimp σ := by
  classical
  obtain ⟨τ, hτ, htop⟩ := L.chain_exists_top (L.sd.supp_nonempty hu.2.1) hu.2.2.2
  have hsupp : L.supp (L.beta u) = τ.1 := L.supp_beta hu hτ htop
  constructor
  · intro h
    have hτB : τ.1 ∈ B := by
      have := h.2 hτ
      simpa [markedVerts] using this
    refine mem_iUnion₂.2 ⟨τ.1, hτB, L.openSimplex_subset_closedSimp _ ⟨L.beta_mem hu, hsupp⟩⟩
  · intro h
    obtain ⟨σ, hσB, hσ⟩ := mem_iUnion₂.1 h
    have hτσ : τ.1 ⊆ σ := by
      intro v hv
      rw [← hsupp, L.mem_supp] at hv
      by_contra hvσ
      exact hv (hσ.2.2 v hvσ)
    have hτB : τ.1 ∈ B := hdown σ hσB τ.1 hτσ (L.ne _ τ.2)
    refine ⟨hu, fun ρ hρ => ?_⟩
    simp only [markedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdown τ.1 hτB ρ.1 (htop ρ hρ) (L.ne _ ρ.2)

/-- **Vanishing transports along homeomorphisms.** -/
theorem restrict_zero_homeo (k : Type) [Field k] {T T' : TopCat.{0}} (Φ : T ≃ₜ T') (S : Set T) {n : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj T') n)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU S)) n
      (ConstCoh.Hmap k (TopCat.toSSet.map (TopCat.ofHom (Φ : C(T, T')))) n c) = 0) :
    ConstCoh.Hmap k (TopCat.toSSet.map (inclU (Φ '' S))) n c = 0 := by
  let ψ : TopCat.of S ≅ TopCat.of (Φ '' S) := TopCat.isoOfHomeo (Φ.image S)
  have heq : inclU S ≫ TopCat.ofHom (Φ : C(T, T')) = ψ.hom ≫ inclU (Φ '' S) := rfl
  apply (ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map ψ.hom) n).1
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, ← heq, Functor.map_comp, ConstCoh.Hmap_comp_apply, hc,
    map_zero]

lemma restrict_zero_homeo' (k : Type) [Field k] {T T' : TopCat.{0}} (Φ : T ≃ₜ T') (S : Set T) {n : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj T') n)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU (Φ '' S))) n c = 0) :
    ConstCoh.Hmap k (TopCat.toSSet.map (inclU S)) n
      (ConstCoh.Hmap k (TopCat.toSSet.map (TopCat.ofHom (Φ : C(T, T')))) n c) = 0 := by
  let ψ : TopCat.of S ≅ TopCat.of (Φ '' S) := TopCat.isoOfHomeo (Φ.image S)
  have heq : inclU S ≫ TopCat.ofHom (Φ : C(T, T')) = ψ.hom ≫ inclU (Φ '' S) := rfl
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, heq, Functor.map_comp, ConstCoh.Hmap_comp_apply, hc,
    map_zero]

variable {n : ℕ}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
