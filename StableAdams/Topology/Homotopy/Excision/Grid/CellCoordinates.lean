/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Homotopy.Excision.Grid.Basic
public import StableAdams.Topology.Homotopy.Excision.RadialPush
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Coordinates on grid cells and band counts

Each cell `Q` of the grid is parametrized by the cube `I^(free Q)`: `cellEmb Q` is the affine map onto
`cellSet Q` and `cellCoord Q` a right inverse of it on the cell (`cellEmb_cellCoord`). The
boundary of the cube corresponds to the boundary of the cell (`cellEmb_mem_bdry_iff`).

For `0 < θ₁ ≤ θ₂ < 1` the *band* `bandSet K θ₁ θ₂` is the union of the subintervals
`[(e + θ₁) / K, (e + θ₂) / K]` of the grid intervals, and `bandNum K θ₁ θ₂ x` counts the coordinates of `x`
in it. On a cell this count is the number of cube coordinates in `[θ₁, θ₂]` (`bandNum_cellEmb`).
The bands `[1/8, 3/8]` and `[5/8, 7/8]` are disjoint (`disjoint_bandSet`), and `{x | r ≤ bandNum x}` is
closed (`isClosed_bandNum_ge`).
-/

noncomputable section

open Set TauCeti
open scoped unitInterval Topology

namespace StableAdams.PLocalPicardGroup.HomotopyExcision.Grid

variable {K : ℕ} {M : Type*} [Fintype M] [DecidableEq M]

/-- The free coordinates as a type. -/
abbrev FreeIdx (Q : Cell M K) := {i // i ∈ free Q}

theorem Seg.hi_edge_le (hK : 0 < K) (e : Fin K) : ((e : ℝ) + 1) / K ≤ 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_one hK']; exact_mod_cast e.2

theorem Seg.lo_le (s : Seg K) (hK : 0 < K) : 0 ≤ s.lo ∧ s.lo ≤ 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  cases s with
  | vert v =>
    refine ⟨div_nonneg (Nat.cast_nonneg _) hK'.le, ?_⟩
    simp only [Seg.lo_vert]; rw [div_le_one hK']; exact_mod_cast Nat.lt_succ_iff.1 v.2
  | edge e =>
    refine ⟨div_nonneg (Nat.cast_nonneg _) hK'.le, ?_⟩
    simp only [Seg.lo_edge]; rw [div_le_one hK']; exact_mod_cast e.2.le

/-- The affine parametrization of a cell by the cube of its free coordinates. -/
def cellEmb (hK : 0 < K) (Q : Cell M K) (y : I^(FreeIdx Q)) : I^M := fun i =>
  if h : i ∈ free Q then
    ⟨(Q i).lo + (y ⟨i, h⟩ : ℝ) / K, by
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have hy0 := (y ⟨i, h⟩).2.1; have hy1 := (y ⟨i, h⟩).2.2
      rw [mem_free] at h
      cases hq : Q i with
      | vert v => rw [hq] at h; exact absurd h (by simp)
      | edge e =>
        simp only [Seg.lo_edge]
        constructor
        · positivity
        · have := Seg.hi_edge_le hK e
          rw [← add_div]; rw [div_le_one hK'] at this ⊢; linarith⟩
  else ⟨(Q i).lo, (Q i).lo_le hK⟩

/-- The inverse coordinates on a cell. -/
def cellCoord (Q : Cell M K) (x : I^M) : I^(FreeIdx Q) := fun j =>
  projIcc 0 1 zero_le_one ((K : ℝ) * ((x j : ℝ) - (Q j).lo))

theorem continuous_cellEmb (hK : 0 < K) (Q : Cell M K) : Continuous (cellEmb hK Q) := by
  refine continuous_pi fun i => ?_
  unfold cellEmb
  split_ifs with h
  · exact (continuous_const.add ((continuous_apply _).subtype_val.div_const _)).subtype_mk _
  · exact continuous_const

omit [DecidableEq M] in
theorem continuous_cellCoord (Q : Cell M K) : Continuous (cellCoord Q) := by
  refine continuous_pi fun j => ?_
  unfold cellCoord
  exact continuous_projIcc.comp (continuous_const.mul ((continuous_apply _).subtype_val.sub continuous_const))

theorem cellEmb_apply_free (hK : 0 < K) (Q : Cell M K) (y : I^(FreeIdx Q)) (j : FreeIdx Q) :
    (cellEmb hK Q y j : ℝ) = (Q j).lo + (y j : ℝ) / K := by
  simp [cellEmb, j.2]

theorem cellEmb_apply_not_free (hK : 0 < K) (Q : Cell M K) (y : I^(FreeIdx Q)) {i : M}
    (hi : i ∉ free Q) : (cellEmb hK Q y i : ℝ) = (Q i).lo := by
  simp [cellEmb, hi]

omit [DecidableEq M] in
theorem edge_of_free {Q : Cell M K} {i : M} (h : i ∈ free Q) : ∃ e, Q i = Seg.edge e := by
  rw [mem_free] at h
  cases hq : Q i with
  | vert v => rw [hq] at h; exact absurd h (by simp)
  | edge e => exact ⟨e, rfl⟩

omit [DecidableEq M] in
theorem vert_of_not_free {Q : Cell M K} {i : M} (h : i ∉ free Q) : ∃ v, Q i = Seg.vert v := by
  rw [mem_free] at h
  cases hq : Q i with
  | vert v => exact ⟨v, rfl⟩
  | edge e => rw [hq] at h; exact absurd rfl h

theorem cellEmb_mem (hK : 0 < K) (Q : Cell M K) (y : I^(FreeIdx Q)) : cellEmb hK Q y ∈ cellSet Q := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  intro i
  by_cases hi : i ∈ free Q
  · have := cellEmb_apply_free hK Q y ⟨i, hi⟩
    simp only at this
    rw [this]
    obtain ⟨e, he⟩ := edge_of_free hi
    rw [he]
    have hy0 := (y ⟨i, hi⟩).2.1; have hy1 := (y ⟨i, hi⟩).2.2
    simp only [Seg.lo_edge, Seg.hi_edge]
    constructor
    · have : 0 ≤ (y ⟨i, hi⟩ : ℝ) / K := by positivity
      linarith
    · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hK'.le
  · rw [cellEmb_apply_not_free hK Q y hi]
    obtain ⟨v, hv⟩ := vert_of_not_free hi
    rw [hv]; simp

theorem cellEmb_cellCoord (hK : 0 < K) (Q : Cell M K) {x : I^M} (hx : x ∈ cellSet Q) :
    cellEmb hK Q (cellCoord Q x) = x := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  funext i
  apply Subtype.ext
  by_cases hi : i ∈ free Q
  · rw [cellEmb_apply_free hK Q _ ⟨i, hi⟩]
    obtain ⟨e, he⟩ := edge_of_free hi
    have h1 := (hx i).1; have h2 := (hx i).2
    rw [he] at h1 h2
    simp only [Seg.lo_edge, Seg.hi_edge] at h1 h2
    simp only [cellCoord, he, Seg.lo_edge]
    have hmem : (K : ℝ) * ((x i : ℝ) - (e : ℝ) / K) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · have : (e : ℝ) / K ≤ x i := h1
        nlinarith
      · rw [le_div_iff₀ hK'] at h2
        have : (K : ℝ) * ((x i : ℝ) - (e : ℝ) / K) = (x i : ℝ) * K - e := by field_simp
        rw [this]; linarith
    rw [Set.projIcc_of_mem _ hmem]
    field_simp; ring
  · rw [cellEmb_apply_not_free hK Q _ hi]
    obtain ⟨v, hv⟩ := vert_of_not_free hi
    have h1 := (hx i).1; have h2 := (hx i).2
    rw [hv] at h1 h2 ⊢
    exact le_antisymm h1 h2

/-- The parametrization carries the boundary of the cube onto the boundary of the cell. -/
theorem cellEmb_mem_bdry_iff (hK : 0 < K) (Q : Cell M K) (y : I^(FreeIdx Q)) :
    cellEmb hK Q y ∈ bdry Q ↔ y ∈ Cube.boundary (FreeIdx Q) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  constructor
  · rintro ⟨-, i, hi, hxi⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [cellEmb_apply_free hK Q y ⟨i, hi⟩] at hxi
    obtain ⟨e, he⟩ := edge_of_free hi
    simp only [he, Seg.lo_edge, Seg.hi_edge] at hxi
    rcases hxi with h | h
    · left; apply Subtype.ext
      have : (y ⟨i, hi⟩ : ℝ) / K = 0 := by linarith
      simpa [hK'.ne'] using this
    · right; apply Subtype.ext
      have : (y ⟨i, hi⟩ : ℝ) / K = 1 / K := by rw [add_div] at h; linarith
      rw [div_left_inj' hK'.ne'] at this
      simpa using this
  · rintro ⟨j, hj⟩
    refine ⟨cellEmb_mem hK Q y, j.1, j.2, ?_⟩
    rw [cellEmb_apply_free hK Q y j]
    obtain ⟨e, he⟩ := edge_of_free j.2
    simp only [he, Seg.lo_edge, Seg.hi_edge]
    rcases hj with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp [add_div]

/-! ### Bands -/

/-- The band `⋃_e [(e + θ₁) / K, (e + θ₂) / K]`. -/
def bandSet (K : ℕ) (θ₁ θ₂ : ℝ) : Set ℝ := {r | ∃ e : Fin K, ((e : ℝ) + θ₁) / K ≤ r ∧ r ≤ ((e : ℝ) + θ₂) / K}

open Classical in
/-- The number of coordinates of `x` in the band. -/
def bandNum (K : ℕ) (θ₁ θ₂ : ℝ) (x : I^M) : ℕ :=
  (Finset.univ.filter fun i => (x i : ℝ) ∈ bandSet K θ₁ θ₂).card

theorem isClosed_bandSet (K : ℕ) (θ₁ θ₂ : ℝ) : IsClosed (bandSet K θ₁ θ₂) := by
  have : bandSet K θ₁ θ₂ = ⋃ e : Fin K, Icc (((e : ℝ) + θ₁) / K) (((e : ℝ) + θ₂) / K) := by
    ext r; simp [bandSet]
  rw [this]
  exact isClosed_iUnion_of_finite fun _ => isClosed_Icc

omit [DecidableEq M] in
/-- The superlevel sets of the band count are closed. -/
theorem isClosed_bandNum_ge (K : ℕ) (θ₁ θ₂ : ℝ) (r : ℕ) :
    IsClosed {x : I^M | r ≤ bandNum K θ₁ θ₂ x} := by
  classical
  have : {x : I^M | r ≤ bandNum K θ₁ θ₂ x} =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset M => r ≤ S.card),
        ⋂ i ∈ S, {x : I^M | (x i : ℝ) ∈ bandSet K θ₁ θ₂} := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, mem_iInter,
      exists_prop]
    constructor
    · intro h
      exact ⟨_, h, fun i hi => by simpa using hi⟩
    · rintro ⟨S, hS, hx⟩
      refine hS.trans (Finset.card_le_card fun i hi => ?_)
      simpa using hx i hi
  rw [this]
  exact isClosed_biUnion_finset fun S _ => isClosed_biInter fun i _ =>
    (isClosed_bandSet K θ₁ θ₂).preimage (continuous_apply i).subtype_val

/-- The lower and upper bands are disjoint. -/
theorem disjoint_bandSet (hK : 0 < K) :
    Disjoint (bandSet K (1 / 8) (3 / 8)) (bandSet K (5 / 8) (7 / 8)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [Set.disjoint_left]
  rintro r ⟨e, h1, h2⟩ ⟨e', h3, h4⟩
  rw [div_le_iff₀ hK'] at h1 h3
  rw [le_div_iff₀ hK'] at h2 h4
  have he : (e : ℝ) < e' + 1 := by linarith
  have he' : (e' : ℝ) < e + 1 := by linarith
  have : (e : ℕ) = e' := by
    have a : (e : ℕ) < e' + 1 := by exact_mod_cast he
    have b : (e' : ℕ) < e + 1 := by exact_mod_cast he'
    omega
  have : (e : ℝ) = e' := by exact_mod_cast this
  linarith

/-- A grid value is not in a band strictly inside `(0, 1)`. -/
theorem not_mem_bandSet_of_isGrid {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : θ₂ < 1) (hK : 0 < K) {r : ℝ}
    (hr : IsGrid K r) : r ∉ bandSet K θ₁ θ₂ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨v, rfl⟩ := hr
  rintro ⟨e, ha, hb⟩
  rw [div_le_div_iff_of_pos_right hK'] at ha hb
  have : (e : ℕ) < v := by exact_mod_cast (show (e : ℝ) < v by linarith)
  have : (v : ℕ) < e + 1 := by exact_mod_cast (show (v : ℝ) < e + 1 by linarith)
  omega

/-- **On a cell the band count is the number of cube coordinates in `[θ₁, θ₂]`.** -/
theorem bandNum_cellEmb {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h2 : θ₂ < 1) (hK : 0 < K)
    (Q : Cell M K) (y : I^(FreeIdx Q)) :
    bandNum K θ₁ θ₂ (cellEmb hK Q y) = bandCount θ₁ θ₂ y := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  unfold bandNum bandCount
  -- Both count the free coordinates whose cube coordinate is in `[θ₁, θ₂]`.
  refine (Finset.card_bij (fun i hi => (⟨i, ?_⟩ : FreeIdx Q)) ?_ ?_ ?_).symm.symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnf
    rw [cellEmb_apply_not_free hK Q y hnf] at hi
    obtain ⟨v, hv⟩ := vert_of_not_free hnf
    rw [hv] at hi
    exact not_mem_bandSet_of_isGrid h1 h2 hK ⟨v, rfl⟩ hi
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hif : i ∈ free Q := by
      by_contra hnf
      rw [cellEmb_apply_not_free hK Q y hnf] at hi
      obtain ⟨v, hv⟩ := vert_of_not_free hnf
      rw [hv] at hi
      exact not_mem_bandSet_of_isGrid h1 h2 hK ⟨v, rfl⟩ hi
    rw [cellEmb_apply_free hK Q y ⟨i, hif⟩] at hi
    obtain ⟨e', he'1, he'2⟩ := hi
    obtain ⟨e, he⟩ := edge_of_free hif
    simp only [he, Seg.lo_edge] at he'1 he'2
    rw [← add_div, div_le_div_iff_of_pos_right hK'] at he'1 he'2
    have hy0 := (y ⟨i, hif⟩).2.1; have hy1 := (y ⟨i, hif⟩).2.2
    have : (e : ℕ) = e' := by
      have a : (e : ℝ) < e' + 1 := by linarith
      have b : (e' : ℝ) < e + 1 := by linarith
      have a' : (e : ℕ) < e' + 1 := by exact_mod_cast a
      have b' : (e' : ℕ) < e + 1 := by exact_mod_cast b
      omega
    have hee : (e : ℝ) = e' := by exact_mod_cast this
    exact ⟨by linarith, by linarith⟩
  · intro i _ j _ h
    exact congrArg Subtype.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cellEmb_apply_free hK Q y j]
    obtain ⟨e, he⟩ := edge_of_free j.2
    simp only [he, Seg.lo_edge]
    refine ⟨e, ?_, ?_⟩
    · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [hj.1]) hK'.le
    · rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [hj.2]) hK'.le

end StableAdams.PLocalPicardGroup.HomotopyExcision.Grid
