module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Exhaustive
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.ExactCouple
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Naturality.DegenerateCouple
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.EdgeMap.IdentityCell

/-!
# The skeletal couple degenerates

Let `Y` be a simplicial set and consider the skeletal filtration `fil (𝟙 Y)` of `Y` by its
skeleta.  The cells of the identity `𝟙 Y` over the nondegenerate `d`-simplices `σ` of `Y` are
the simplices `Δ[d]` themselves (`Row0.idCellIso`), so the `E¹`-term
`E¹_{d,q} = H_{d+q}(skel_{d+1} Y, skel_d Y)` is the direct sum over the nondegenerate
`d`-simplices `σ` of `H_{d+q}(Δ[d], ∂Δ[d])`.  This vanishes for `q ≥ 1`.

## Main results

* `isZero_E1_skel`, `isZero_E2_skel`: `E¹_{d,q}` and `E²_{d,q}` of the skeletal filtration of `Y`
  vanish for `q ≥ 1`.
* `skelEdgeBaseIso`: consequently the base edge map is an isomorphism
  `H_d(Y) ≅ E²_{d,0}` of the skeletal couple (cellular homology: `E²_{d,0}` is the homology of the
  cellular chain complex `E¹_{•,0}` of `Y`).
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits Simplicial Opposite

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) (Y : SSet.{u})

/-- A coproduct of zero objects is a zero object. -/
lemma Row0.isZero_sigma {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} (f : ι → C)
    [HasCoproduct f] (hf : ∀ i, IsZero (f i)) : IsZero (∐ f) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i => (hf i).eq_of_src _ _

/-- **The `E¹`-term of the skeletal filtration vanishes for `q ≥ 1`**: it is the direct sum of the
relative homology groups `H_{d+q}(Δ[d], ∂Δ[d])` over the nondegenerate `d`-simplices of `Y`. -/
theorem isZero_E1_skel (d q : ℕ) (hq : 1 ≤ q) :
    IsZero (E1 A (fil (𝟙 Y)) (fil_mono (𝟙 Y)) d q) := by
  have h : IsZero (∐ fun σ : Y.nonDegenerate d => (cellPair (𝟙 Y) σ).homology A (d + q)) :=
    Row0.isZero_sigma _ fun σ =>
      Row0.isZero_homology_cellPair_id A σ q (d + q) (by omega) (Nat.add_comm q d)
  exact h.of_iso (filHomologyIso (𝟙 Y) d A (d + q))

/-- **The `E²`-term of the skeletal filtration vanishes for `q ≥ 1`**. -/
theorem isZero_E2_skel (d q : ℕ) (hq : 1 ≤ q) :
    IsZero (E2 A (fil (𝟙 Y)) (fil_mono (𝟙 Y)) d q) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_E1_skel A Y d q hq)

/-- The base edge map of the skeletal couple of `Y` is an isomorphism `H_d(Y) ≅ E²_{d,0}`, since
all the rows `q ≥ 1` of `E²` vanish. -/
instance isIso_edgeBase_skel (d : ℕ) :
    IsIso (edgeBase A (fil (𝟙 Y)) (fil_mono (𝟙 Y)) (fil_zero (𝟙 Y)) (fil_hfil (𝟙 Y)) d) :=
  isIso_edgeBase_of_forall_isZero A (fil (𝟙 Y)) (fil_mono (𝟙 Y)) (fil_zero (𝟙 Y))
    (fil_hfil (𝟙 Y)) (fun p q hq => isZero_E2_skel A Y p q hq) d

/-- **Cellular homology.**  The base edge map is an isomorphism
`H_d(Y; A) ≅ E²_{d,0}` for the skeletal filtration of the simplicial set `Y`. -/
noncomputable def skelEdgeBaseIso (d : ℕ) :
    SSet.homology Y A d ≅ E2 A (fil (𝟙 Y)) (fil_mono (𝟙 Y)) d 0 :=
  asIso (edgeBase A (fil (𝟙 Y)) (fil_mono (𝟙 Y)) (fil_zero (𝟙 Y)) (fil_hfil (𝟙 Y)) d)

/-- The forward map of `skelEdgeBaseIso` is the base edge map. -/
@[simp]
theorem skelEdgeBaseIso_hom (d : ℕ) :
    (skelEdgeBaseIso A Y d).hom =
      edgeBase A (fil (𝟙 Y)) (fil_mono (𝟙 Y)) (fil_zero (𝟙 Y)) (fil_hfil (𝟙 Y)) d :=
  rfl

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
