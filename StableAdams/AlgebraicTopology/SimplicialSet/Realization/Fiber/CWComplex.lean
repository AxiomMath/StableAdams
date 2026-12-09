module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.OpenCell
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.WeakTopology
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CellBoundary
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set Metric
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.RealizationCW

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ}
    (σ : L.nonDegenerate m) (b : stdSimplex ℝ (Fin (m + 1)))

def faceCellsAt {n : ℕ} (s : K _⦋n⦌) (d : ℕ) : Set (Cell f σ d) :=
  {c | c.1 ∈ faceCells f σ s}

theorem finite_faceCellsAt {n : ℕ} (s : K _⦋n⦌) (d : ℕ) :
    (faceCellsAt f σ s d).Finite :=
  (finite_faceCells f σ s).preimage Subtype.val_injective.injOn

theorem cellChi_mapsTo_sphere {n : ℕ} (c : Cell f σ n) (hb : ∀ j, 0 < b j) :
    MapsTo (cellChi f σ b c hb) (sphere 0 1)
      (⋃ (d < n) (e ∈ (finite_faceCellsAt f σ c.1.τ.1 d).toFinset),
        cellCharMap f σ b e hb '' closedBall 0 1) := by
  intro x hx
  have hx' := sphere_subset_closedBall hx
  have hnb : x ∉ ball (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm] at hx
    rw [mem_ball_zero_iff, hx]
    exact lt_irrefl _
  let w := indexedDisk f σ b c hb ⟨x, hx'⟩
  have h0 : ∃ j, w.1 j = 0 := by
    have hn : ¬ ∀ j, 0 < w.1 j :=
      fun h ↦ hnb ((indexedDisk_pos_iff f σ b c hb ⟨x, hx'⟩).1 h)
    simp only [not_forall, not_lt] at hn
    obtain ⟨j, hj⟩ := hn
    exact ⟨j, le_antisymm hj (w.1.2.1 j)⟩
  obtain ⟨e, t, θ, _, hen, hed, hθ, he⟩ := boundary_lower_cell f σ b c.1 hb w h0
  let e' : Cell f σ (∑ j, blockDim e.α.toOrderHom j) := ⟨e, rfl⟩
  have hd : (∑ j, blockDim e.α.toOrderHom j) < n := by
    rw [cell_dimension]
    have hc : c.1.n - m = n := (cell_dimension f σ c.1).symm.trans c.2
    omega
  have hf : e' ∈ faceCellsAt f σ c.1.τ.1 _ := ⟨le_of_lt hen, θ, hθ⟩
  simp only [mem_iUnion]
  refine ⟨_, hd, e', (Set.Finite.mem_toFinset _).2 hf, ?_⟩
  change cellChi f σ b c hb x ∈ cellChi f σ b e' hb '' closedBall 0 1
  rw [cellChi_image_closedBall, cellChi_of_mem f σ b c hb hx']
  exact ⟨t, he.symm⟩

def fibreCW (hb : ∀ j, 0 < b j) : CWComplex (univ : Set (ActualFibre f σ b)) where
  cell n := Cell f σ n
  map n c := cellCharMap f σ b c hb
  source_eq n c := rfl
  continuousOn n c := (continuous_cellChi f σ b c hb).continuousOn
  continuousOn_symm n c := continuousOn_cellCharMap_symm f σ b c hb
  pairwiseDisjoint' := by
    rintro ⟨n, c⟩ _ ⟨n', c'⟩ _ hne
    simp only [Function.onFun]
    change Disjoint (cellChi f σ b c hb '' _) (cellChi f σ b c' hb '' _)
    rw [cellChi_image_ball, cellChi_image_ball, Set.disjoint_left]
    rintro z ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    have hcc : c.1 = c'.1 := fibreCell_eq_of_interior_eq f σ b hw hw' he.symm
    have hnn : n = n' := c.2.symm.trans (hcc ▸ c'.2)
    subst n'
    exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hcc)))
  mapsTo' n c := ⟨fun d ↦ (finite_faceCellsAt f σ c.1.τ.1 d).toFinset,
    cellChi_mapsTo_sphere f σ b c hb⟩
  closed' A _ hA := by
    rw [isClosed_iff_cells f σ b hb]
    intro c
    let e : Cell f σ (∑ j, blockDim c.α.toOrderHom j) := ⟨c, rfl⟩
    have hc := (hA _ e).preimage (characteristic f σ b c).continuous
    change IsClosed (characteristic f σ b c ⁻¹'
      (A ∩ cellChi f σ b e hb '' closedBall 0 1)) at hc
    rwa [cellChi_image_closedBall, preimage_inter, preimage_range, inter_univ] at hc
  union' := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨c, w, _, rfl⟩ := characteristic_cover f σ b hb z
    simp only [mem_iUnion]
    refine ⟨_, (⟨c, rfl⟩ : Cell f σ _), ?_⟩
    change _ ∈ cellChi f σ b ⟨c, rfl⟩ hb '' closedBall 0 1
    rw [cellChi_image_closedBall]
    exact mem_range_self _

theorem actual_fibre_cw (hb : ∀ j, 0 < b j) :
    Nonempty (CWComplex (univ : Set (ActualFibre f σ b))) :=
  ⟨fibreCW f σ b hb⟩

end StableAdams.ArithmeticFractureSquare.SlicedFibre
