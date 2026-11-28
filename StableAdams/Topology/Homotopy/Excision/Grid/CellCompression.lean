/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Homotopy.Excision.Grid.CellCoordinates
public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Excision.CubeCompression

@[expose] public section

/-!
# Operations on single grid cells

* `carrier_subset`: the carrier of a point of a cell is a face of that cell.
* `exists_grid_labels`: **Lebesgue labelling.** If `interior A ∪ interior B = univ`, every map
  `f : I^M → X` admits a grid fine enough that every cell is mapped into `A` or into `B`.
* `exists_cell_compress`, `exists_vertex_compress`: compression of a cell relative to its boundary
  from relative connectivity (through `exists_compress_cube` read in cell coordinates), and of a
  vertex along a path.
* `exists_cell_push`: the band push (`exists_band_push`) read in cell coordinates.
-/

noncomputable section

open Set Metric TauCeti
open scoped unitInterval Topology

namespace StableAdams.PLocalPicardGroup.HomotopyExcision.Grid

variable {K : ℕ} {M : Type*} [Fintype M] [DecidableEq M]

omit [Fintype M] [DecidableEq M] in
/-- The carrier of a point of a cell is a face of the cell. -/
theorem carrier_subset (hK : 0 < K) {Q : Cell M K} {x : I^M} (hx : x ∈ cellSet Q) :
    cellSet (carrier hK x) ⊆ cellSet Q := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  intro y hy i
  have hyi := hy i
  unfold carrier at hyi
  split_ifs at hyi with hg
  · -- `y i = x i`.
    have hc := hg.choose_spec
    simp only [Seg.lo_vert, Seg.hi_vert] at hyi
    have : (y i : ℝ) = x i := by rw [hc]; exact le_antisymm hyi.2 hyi.1
    rw [this]; exact hx i
  · -- `Q i` is the edge containing `x i` in its interior.
    simp only [Seg.lo_edge, Seg.hi_edge] at hyi
    cases h : Q i with
    | vert v => exact absurd (isGrid_of_vert hx h) hg
    | edge e =>
      have h1 := (hx i).1; have h2 := (hx i).2
      rw [h] at h1 h2
      simp only [Seg.lo_edge, Seg.hi_edge] at h1 h2 ⊢
      have hne1 : (x i : ℝ) ≠ (e : ℝ) / K := fun h' => hg ⟨⟨e, by omega⟩, h'⟩
      have hne2 : (x i : ℝ) ≠ ((e : ℝ) + 1) / K := fun h' => hg ⟨⟨e + 1, by omega⟩, by
        rw [h']; simp⟩
      have hl : (e : ℝ) < K * x i := by
        have := lt_of_le_of_ne h1 (Ne.symm hne1); rw [div_lt_iff₀ hK'] at this; linarith
      have hu : K * (x i : ℝ) < e + 1 := by
        have := lt_of_le_of_ne h2 hne2; rw [lt_div_iff₀ hK'] at this; linarith
      have hfloor : Nat.floor ((K : ℝ) * x i) = e := by
        rw [Nat.floor_eq_iff (mul_nonneg hK'.le (x i).2.1)]; exact ⟨hl.le, hu⟩
      have hidx : (edgeIdx K hK (x i) : ℕ) = e := by simp only [edgeIdx, hfloor]; omega
      rw [hidx] at hyi
      exact hyi

omit [DecidableEq M] in
/-- Points of a cell are within `1 / K` of each other. -/
theorem dist_le_of_mem_cellSet (hK : 0 < K) {Q : Cell M K} {x y : I^M} (hx : x ∈ cellSet Q)
    (hy : y ∈ cellSet Q) : dist x y ≤ 1 / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have hw : (Q i).hi - (Q i).lo ≤ 1 / K := by
    cases Q i with
    | vert v => simp only [Seg.hi_vert, Seg.lo_vert, sub_self]; positivity
    | edge e => simp only [Seg.hi_edge, Seg.lo_edge]; rw [← sub_div]; ring_nf; exact le_rfl
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

/-- Every cell is nonempty. -/
theorem cellSet_nonempty (hK : 0 < K) (Q : Cell M K) : (cellSet Q).Nonempty :=
  ⟨cellEmb hK Q (fun _ => 0), cellEmb_mem hK Q _⟩

/-- **Lebesgue labelling.** -/
theorem exists_grid_labels {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : interior A ∪ interior B = univ) (f : C(I^M, X)) :
    ∃ K : ℕ, ∃ _ : 0 < K, ∀ Q : Cell M K, cellSet Q ⊆ f ⁻¹' A ∨ cellSet Q ⊆ f ⁻¹' B := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := I^M))
    (c := fun b : Bool => f ⁻¹' (if b then interior A else interior B))
    (fun b => by cases b <;> exact isOpen_interior.preimage f.continuous)
    (fun x _ => by
      have : f x ∈ interior A ∪ interior B := hAB ▸ mem_univ _
      rcases this with h | h
      · exact mem_iUnion.2 ⟨true, h⟩
      · exact mem_iUnion.2 ⟨false, h⟩)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hK0 : 0 < K := by
    have : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 1 / δ).trans hK
    exact_mod_cast this
  have hKδ : 1 / (K : ℝ) < δ := by
    rw [div_lt_iff₀ (by exact_mod_cast hK0)]
    rw [div_lt_iff₀ hδ] at hK; linarith
  refine ⟨K, hK0, fun Q => ?_⟩
  obtain ⟨x, hx⟩ := cellSet_nonempty hK0 Q
  obtain ⟨b, hb⟩ := hball x (mem_univ _)
  have hsub : cellSet Q ⊆ ball x δ := fun y hy => by
    rw [mem_ball, dist_comm]; exact (dist_le_of_mem_cellSet hK0 hx hy).trans_lt hKδ
  cases b
  · right; intro y hy
    have := hb (hsub hy)
    simp only [Bool.false_eq_true, ↓reduceIte, mem_preimage] at this
    exact (interior_subset this : f y ∈ B)
  · left; intro y hy
    have := hb (hsub hy)
    simp only [↓reduceIte, mem_preimage] at this
    exact (interior_subset this : f y ∈ A)

/-! ### Compressing and pushing a single cell -/

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- **Compression of a positive-dimensional cell** relative to its boundary, from triviality of
`π_{dim Q}(A, A ∩ B, c)` and path connectedness of `A ∩ B`. -/
theorem exists_cell_compress (hK : 0 < K) {c : ↥(A ∩ B)} (hC : IsPathConnected (A ∩ B)) {Q : Cell M K}
    {i : ℕ} (hQ : dim Q = i + 1)
    (h : Subsingleton (TauCeti.RelHomotopyGroup (Fin i) (srcPair A B c)))
    (f : C(I^M, X)) (hfA : ∀ x ∈ cellSet Q, f x ∈ A) (hfB : ∀ x ∈ bdry Q, f x ∈ B) :
    ∃ E : I × (I^M) → X, Continuous E ∧ (∀ x ∈ cellSet Q, E (0, x) = f x) ∧
      (∀ t, ∀ x ∈ bdry Q, E (t, x) = f x) ∧ (∀ t, ∀ x ∈ cellSet Q, E (t, x) ∈ A) ∧
      ∀ x ∈ cellSet Q, E (1, x) ∈ A ∩ B := by
  have hcard : Fintype.card (FreeIdx Q) = i + 1 := by
    rw [Fintype.card_coe]; exact hQ
  let g : C(I^(FreeIdx Q), X) := f.comp ⟨cellEmb hK Q, continuous_cellEmb hK Q⟩
  obtain ⟨H, hH0, hHb, hHA, hH1⟩ := exists_compress_cube hC hcard h g
    (fun y => hfA _ (cellEmb_mem hK Q y))
    (fun y hy => hfB _ ((cellEmb_mem_bdry_iff hK Q y).2 hy))
  refine ⟨fun p => H (p.1, cellCoord Q p.2),
    H.continuous.comp (continuous_fst.prodMk ((continuous_cellCoord Q).comp continuous_snd)),
    fun x hx => ?_, fun t x hx => ?_, fun t x _ => hHA _, fun x _ => hH1 _⟩
  · change H (0, cellCoord Q x) = f x
    rw [hH0]; change f (cellEmb hK Q (cellCoord Q x)) = f x
    rw [cellEmb_cellCoord hK Q hx]
  · change H (t, cellCoord Q x) = f x
    have hb : cellCoord Q x ∈ Cube.boundary (FreeIdx Q) := by
      rw [← cellEmb_mem_bdry_iff hK Q, cellEmb_cellCoord hK Q hx.1]; exact hx
    rw [hHb t _ hb]; change f (cellEmb hK Q (cellCoord Q x)) = f x
    rw [cellEmb_cellCoord hK Q hx.1]

/-- **Compression of a vertex** along a path in `A` to `c`. -/
theorem exists_vertex_compress (hK : 0 < K) (hA : IsPathConnected A) (c : ↥(A ∩ B))
    {Q : Cell M K} (hQ : dim Q = 0) (f : C(I^M, X)) (hfA : ∀ x ∈ cellSet Q, f x ∈ A) :
    ∃ E : I × (I^M) → X, Continuous E ∧ (∀ x ∈ cellSet Q, E (0, x) = f x) ∧
      (∀ t, ∀ x ∈ bdry Q, E (t, x) = f x) ∧ (∀ t, ∀ x ∈ cellSet Q, E (t, x) ∈ A) ∧
      ∀ x ∈ cellSet Q, E (1, x) ∈ A ∩ B := by
  -- A `0`-cell is a single point.
  have hfree : free Q = ∅ := Finset.card_eq_zero.1 hQ
  let x₀ : I^M := cellEmb hK Q (fun _ => 0)
  have hpt : ∀ x ∈ cellSet Q, x = x₀ := fun x hx => by
    rw [← cellEmb_cellCoord hK Q hx]
    congr 1
    funext j
    have := j.2
    simp [hfree] at this
  obtain ⟨γ, hγ⟩ := exists_compress_point hA c (hfA x₀ (cellEmb_mem hK Q _))
  refine ⟨fun p => γ p.1, γ.continuous.comp continuous_fst, fun x hx => ?_, fun t x hx => ?_,
    fun t x _ => hγ t, fun x _ => ?_⟩
  · rw [hpt x hx]; exact γ.source
  · exact absurd (offGrid_lt_of_mem_bdry hx) (by rw [hQ]; omega)
  · change γ 1 ∈ A ∩ B; rw [γ.target]; exact c.2

/-- **The band push on a cell.** Let `0 < α < a < β < 1` and `r ≤ dim Q`. If every boundary point
`x` of `Q` with `f x ∈ S` has at least `r` coordinates in the band `[α, β]`, then `f` is homotopic on `Q`,
relative to `∂Q` and through values of `f` on `Q`, to a map whose points over `S` have at least `r`
coordinates in the band. -/
theorem exists_cell_push {Y : Type*} [TopologicalSpace Y] (hK : 0 < K) {Q : Cell M K}
    (f : C(I^M, Y)) (S : Set Y) {a α β : ℝ} (hα : 0 < α) (hαa : α < a) (haβ : a < β) (hβ : β < 1)
    {r : ℕ} (hr : r ≤ dim Q)
    (hbd : ∀ x ∈ bdry Q, f x ∈ S → r ≤ bandNum K α β x) :
    ∃ E : I × (I^M) → Y, Continuous E ∧ (∀ x ∈ cellSet Q, E (0, x) = f x) ∧
      (∀ t, ∀ x ∈ bdry Q, E (t, x) = f x) ∧ (∀ t x, ∃ y ∈ cellSet Q, E (t, x) = f y) ∧
      ∀ x ∈ cellSet Q, E (1, x) ∈ S → r ≤ bandNum K α β x := by
  have hcard : r ≤ Fintype.card (FreeIdx Q) := by rw [Fintype.card_coe]; exact hr
  let g : C(I^(FreeIdx Q), Y) := f.comp ⟨cellEmb hK Q, continuous_cellEmb hK Q⟩
  obtain ⟨H, hH0, hHb, hHv, hH1⟩ := exists_band_push g S hα hαa haβ hβ hcard (fun y hy hS => by
    rw [← bandNum_cellEmb hα hβ hK Q y]
    exact hbd _ ((cellEmb_mem_bdry_iff hK Q y).2 hy) hS)
  refine ⟨fun p => H (p.1, cellCoord Q p.2),
    H.continuous.comp (continuous_fst.prodMk ((continuous_cellCoord Q).comp continuous_snd)),
    fun x hx => ?_, fun t x hx => ?_, fun t x => ?_, fun x hx hS => ?_⟩
  · change H (0, cellCoord Q x) = f x
    rw [hH0]; change f (cellEmb hK Q (cellCoord Q x)) = f x
    rw [cellEmb_cellCoord hK Q hx]
  · change H (t, cellCoord Q x) = f x
    have hb : cellCoord Q x ∈ Cube.boundary (FreeIdx Q) := by
      rw [← cellEmb_mem_bdry_iff hK Q, cellEmb_cellCoord hK Q hx.1]; exact hx
    rw [hHb t _ hb]; change f (cellEmb hK Q (cellCoord Q x)) = f x
    rw [cellEmb_cellCoord hK Q hx.1]
  · obtain ⟨y, hy⟩ := hHv (t, cellCoord Q x)
    exact ⟨cellEmb hK Q y, cellEmb_mem hK Q y, hy⟩
  · have := hH1 (cellCoord Q x) hS
    rwa [← bandNum_cellEmb hα hβ hK Q, cellEmb_cellCoord hK Q hx] at this

end StableAdams.PLocalPicardGroup.HomotopyExcision.Grid
