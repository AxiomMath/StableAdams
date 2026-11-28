/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The cubical grid of mesh `1 / K` on `I^M`

A *cell* of the grid is a product of segments, one per coordinate: either a grid point
`v / K` (`Seg.vert`) or a grid interval `[e / K, (e + 1) / K]` (`Seg.edge`). Its free coordinates are those
with an interval, its dimension is their number, and its boundary consists of the points with a free
coordinate at an endpoint.

The `d`-skeleton is the set of points with at most `d` coordinates off the grid. It is the union of the
cells of dimension at most `d` (`mem_skeleton_iff`). Every point lies in a unique cell of the
dimension of its number of off-grid coordinates, its carrier (`carrier`, `eq_carrier`). A point of a
`d`-cell lying in the `(d - 1)`-skeleton is on its boundary (`mem_bdry_of_offGrid_lt`). Every point lies in a
top cell (`top`).
-/

noncomputable section

open Set
open scoped unitInterval Topology

namespace StableAdams.PLocalPicardGroup.HomotopyExcision.Grid

variable {K : ℕ}

/-- One coordinate of a grid cell: a grid point `v / K` or a grid interval `[e / K, (e + 1) / K]`. -/
inductive Seg (K : ℕ)
  | vert (v : Fin (K + 1))
  | edge (e : Fin K)
  deriving DecidableEq

namespace Seg

/-- The lower end. -/
def lo : Seg K → ℝ
  | vert v => (v : ℝ) / K
  | edge e => (e : ℝ) / K

/-- The upper end. -/
def hi : Seg K → ℝ
  | vert v => (v : ℝ) / K
  | edge e => ((e : ℝ) + 1) / K

/-- Whether the segment is an interval. -/
def isEdge : Seg K → Bool
  | vert _ => false
  | edge _ => true

@[simp] theorem isEdge_vert (v : Fin (K + 1)) : (vert v : Seg K).isEdge = false := rfl
@[simp] theorem isEdge_edge (e : Fin K) : (edge e : Seg K).isEdge = true := rfl
@[simp] theorem lo_vert (v : Fin (K + 1)) : (vert v : Seg K).lo = (v : ℝ) / K := rfl
@[simp] theorem hi_vert (v : Fin (K + 1)) : (vert v : Seg K).hi = (v : ℝ) / K := rfl
@[simp] theorem lo_edge (e : Fin K) : (edge e : Seg K).lo = (e : ℝ) / K := rfl
@[simp] theorem hi_edge (e : Fin K) : (edge e : Seg K).hi = ((e : ℝ) + 1) / K := rfl

instance : Fintype (Seg K) :=
  Fintype.ofEquiv (Fin (K + 1) ⊕ Fin K)
    { toFun := fun s => Sum.elim vert edge s
      invFun := fun t => match t with
        | vert v => .inl v
        | edge e => .inr e
      left_inv := by intro s; cases s <;> rfl
      right_inv := by intro t; cases t <;> rfl }

end Seg

variable {M : Type*} [Fintype M]

/-- A cell of the grid. -/
abbrev Cell (M : Type*) (K : ℕ) := M → Seg K

/-- The closed cell. -/
def cellSet (Q : Cell M K) : Set (I^M) := {x | ∀ i, (Q i).lo ≤ x i ∧ (x i : ℝ) ≤ (Q i).hi}

/-- The free coordinates. -/
def free (Q : Cell M K) : Finset M := Finset.univ.filter fun i => (Q i).isEdge = true

/-- The dimension. -/
def dim (Q : Cell M K) : ℕ := (free Q).card

/-- The boundary: points with a free coordinate at an endpoint. -/
def bdry (Q : Cell M K) : Set (I^M) :=
  {x | x ∈ cellSet Q ∧ ∃ i ∈ free Q, (x i : ℝ) = (Q i).lo ∨ (x i : ℝ) = (Q i).hi}

theorem mem_free {Q : Cell M K} {i : M} : i ∈ free Q ↔ (Q i).isEdge = true := by simp [free]

omit [Fintype M] in
theorem isClosed_cellSet (Q : Cell M K) : IsClosed (cellSet Q) := by
  have : cellSet Q = ⋂ i, ({x : I^M | (Q i).lo ≤ x i} ∩ {x | (x i : ℝ) ≤ (Q i).hi}) := by
    ext x; simp [cellSet]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i).subtype_val).inter
    (isClosed_le (continuous_apply i).subtype_val continuous_const)

theorem bdry_subset (Q : Cell M K) : bdry Q ⊆ cellSet Q := fun _ h => h.1

/-! ### Grid values and skeleta -/

/-- A grid value `v / K`. -/
def IsGrid (K : ℕ) (r : ℝ) : Prop := ∃ v : Fin (K + 1), r = (v : ℝ) / K

open Classical in
/-- The number of coordinates of `x` off the grid. -/
def offGrid (K : ℕ) (x : I^M) : ℕ := (Finset.univ.filter fun i => ¬ IsGrid K (x i)).card

/-- The `d`-skeleton. -/
def skeleton (K : ℕ) (d : ℕ) : Set (I^M) := {x | offGrid K x ≤ d}

omit [Fintype M] in
theorem isGrid_of_vert {Q : Cell M K} {x : I^M} (hx : x ∈ cellSet Q) {i : M} {v : Fin (K + 1)}
    (h : Q i = Seg.vert v) : IsGrid K (x i) := by
  have h1 := (hx i).1; have h2 := (hx i).2
  rw [h] at h1 h2
  exact ⟨v, le_antisymm h2 h1⟩

open Classical in
theorem filter_offGrid_subset_free {Q : Cell M K} {x : I^M} (hx : x ∈ cellSet Q) :
    (Finset.univ.filter fun i => ¬ IsGrid K (x i)) ⊆ free Q := by
  classical
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [mem_free]
  cases h : Q i with
  | vert v => exact absurd (isGrid_of_vert hx h) hi
  | edge e => rfl

/-- A point of a cell has at most `dim Q` coordinates off the grid. -/
theorem offGrid_le_dim {Q : Cell M K} {x : I^M} (hx : x ∈ cellSet Q) : offGrid K x ≤ dim Q := by
  classical
  unfold offGrid dim
  convert Finset.card_le_card (filter_offGrid_subset_free hx)

/-- An interval contains grid values only at its endpoints. -/
theorem isGrid_edge {e : Fin K} {r : ℝ} (hK : 0 < K) (h1 : (e : ℝ) / K ≤ r)
    (h2 : r ≤ ((e : ℝ) + 1) / K) (hg : IsGrid K r) : r = (e : ℝ) / K ∨ r = ((e : ℝ) + 1) / K := by
  obtain ⟨v, rfl⟩ := hg
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_div_iff_of_pos_right hK'] at h1 h2
  have h1' : (e : ℕ) ≤ v := by exact_mod_cast h1
  have h2' : (v : ℕ) ≤ e + 1 := by exact_mod_cast h2
  rcases Nat.eq_or_lt_of_le h1' with h | h
  · left; rw [h]
  · right; have : (v : ℕ) = e + 1 := by omega
    rw [this]; push_cast; ring

/-- **A point of a cell with fewer off-grid coordinates than its dimension lies on its boundary.** -/
theorem mem_bdry_of_offGrid_lt (hK : 0 < K) {Q : Cell M K} {x : I^M} (hx : x ∈ cellSet Q)
    (hlt : offGrid K x < dim Q) : x ∈ bdry Q := by
  classical
  refine ⟨hx, ?_⟩
  by_contra hcon
  push Not at hcon
  apply absurd hlt (not_lt.2 _)
  unfold offGrid dim
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_free] at hi
  intro hg
  cases h : Q i with
  | vert v => rw [h] at hi; exact absurd hi (by simp)
  | edge e =>
    have hne := hcon i (mem_free.2 hi)
    have h1 := (hx i).1; have h2 := (hx i).2
    rw [h] at h1 h2 hne
    rcases isGrid_edge hK h1 h2 hg with h' | h'
    · exact hne.1 h'
    · exact hne.2 h'

/-- A boundary point has fewer off-grid coordinates than the dimension. -/
theorem offGrid_lt_of_mem_bdry {Q : Cell M K} {x : I^M} (hx : x ∈ bdry Q) : offGrid K x < dim Q := by
  classical
  obtain ⟨hxQ, i, hi, hxi⟩ := hx
  unfold offGrid dim
  refine Finset.card_lt_card ⟨filter_offGrid_subset_free hxQ, fun hsub => ?_⟩
  have := hsub hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  apply this
  rw [mem_free] at hi
  cases h : Q i with
  | vert v => rw [h] at hi; exact absurd hi (by simp)
  | edge e =>
    rw [h] at hxi
    rcases hxi with h' | h'
    · exact ⟨⟨e, by omega⟩, by rw [h']; rfl⟩
    · exact ⟨⟨e + 1, by omega⟩, by rw [h']; simp⟩

/-! ### Carriers and top cells -/

/-- The index `⌊K r⌋` of the grid interval containing `r ∈ [0, 1]`, clamped. -/
def edgeIdx (K : ℕ) (hK : 0 < K) (r : ℝ) : Fin K :=
  ⟨min (Nat.floor (K * r)) (K - 1), by omega⟩

theorem edgeIdx_le (hK : 0 < K) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((edgeIdx K hK r : ℕ) : ℝ) / K ≤ r ∧ r ≤ (((edgeIdx K hK r : ℕ) : ℝ) + 1) / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hfl := Nat.floor_le (mul_nonneg hK'.le hr0)
  have hlt := Nat.lt_floor_add_one ((K : ℝ) * r)
  simp only [edgeIdx]
  rw [div_le_iff₀ hK', le_div_iff₀ hK']
  constructor
  · calc (((min (Nat.floor (K * r)) (K - 1) : ℕ)) : ℝ) ≤ (Nat.floor ((K : ℝ) * r) : ℝ) := by
          exact_mod_cast min_le_left _ _
      _ ≤ K * r := hfl
      _ = r * K := mul_comm _ _
  · rcases le_or_gt (Nat.floor ((K : ℝ) * r)) (K - 1) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h.le]
      have : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; nlinarith

open Classical in
/-- The carrier of `x`: grid points at its grid coordinates, the containing intervals elsewhere. -/
def carrier (hK : 0 < K) (x : I^M) : Cell M K := fun i =>
  if h : IsGrid K (x i) then Seg.vert h.choose else Seg.edge (edgeIdx K hK (x i))

omit [Fintype M] in
theorem mem_carrier (hK : 0 < K) (x : I^M) : x ∈ cellSet (carrier hK x) := by
  classical
  intro i
  unfold carrier
  split_ifs with h
  · have := h.choose_spec
    simp only [Seg.lo_vert, Seg.hi_vert]
    exact ⟨this.ge, this.le⟩
  · exact edgeIdx_le hK (x i).2.1 (x i).2.2

theorem dim_carrier (hK : 0 < K) (x : I^M) : dim (carrier hK x) = offGrid K x := by
  classical
  unfold dim free offGrid carrier
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> simp [h]

/-- **Uniqueness of carriers.** A cell containing `x` whose dimension is the number of off-grid
coordinates of `x` is the carrier of `x`. -/
theorem eq_carrier (hK : 0 < K) {Q : Cell M K} {x : I^M} (hx : x ∈ cellSet Q)
    (hd : dim Q = offGrid K x) : Q = carrier hK x := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have heq : (Finset.univ.filter fun i => ¬ IsGrid K (x i)) = free Q :=
    Finset.eq_of_subset_of_card_le (filter_offGrid_subset_free hx) (by
      change dim Q ≤ offGrid K x; omega)
  funext i
  unfold carrier
  split_ifs with hg
  · -- A grid coordinate of `x` is not free in `Q`.
    have hnf : i ∉ free Q := by rw [← heq]; simp [hg]
    cases h : Q i with
    | vert v =>
      congr 1
      have h1 := (hx i).1; have h2 := (hx i).2
      rw [h] at h1 h2
      have hv : (x i : ℝ) = (v : ℝ) / K := le_antisymm h2 h1
      have hc : ((hg.choose : ℕ) : ℝ) / K = (v : ℝ) / K := hg.choose_spec.symm.trans hv
      rw [div_left_inj' hK'.ne'] at hc
      exact Fin.ext (by exact_mod_cast hc.symm)
    | edge e => exact absurd (mem_free.2 (by rw [h]; rfl)) hnf
  · have hf : i ∈ free Q := by rw [← heq]; simp [hg]
    rw [mem_free] at hf
    cases h : Q i with
    | vert v => rw [h] at hf; exact absurd hf (by simp)
    | edge e =>
      congr 1
      have h1 := (hx i).1; have h2 := (hx i).2
      rw [h] at h1 h2
      simp only [Seg.lo_edge, Seg.hi_edge] at h1 h2
      have hne1 : (x i : ℝ) ≠ (e : ℝ) / K := fun h' => hg ⟨⟨e, by omega⟩, h'⟩
      have hne2 : (x i : ℝ) ≠ ((e : ℝ) + 1) / K := fun h' => hg ⟨⟨e + 1, by omega⟩, by
        rw [h']; simp⟩
      have hl : (e : ℝ) < K * x i := by
        have := lt_of_le_of_ne h1 (Ne.symm hne1); rw [div_lt_iff₀ hK'] at this; linarith
      have hu : K * (x i : ℝ) < e + 1 := by
        have := lt_of_le_of_ne h2 hne2; rw [lt_div_iff₀ hK'] at this; linarith
      have hfloor : Nat.floor ((K : ℝ) * x i) = e := by
        rw [Nat.floor_eq_iff (mul_nonneg hK'.le (x i).2.1)]; exact ⟨hl.le, hu⟩
      apply Fin.ext
      simp only [edgeIdx, hfloor]
      omega

/-- **The skeleton is the union of the cells of dimension at most `d`.** -/
theorem mem_skeleton_iff (hK : 0 < K) {d : ℕ} {x : I^M} :
    x ∈ skeleton K d ↔ ∃ Q : Cell M K, dim Q ≤ d ∧ x ∈ cellSet Q :=
  ⟨fun h => ⟨carrier hK x, (dim_carrier hK x).trans_le h, mem_carrier hK x⟩,
    fun ⟨_, hQ, hx⟩ => (offGrid_le_dim hx).trans hQ⟩

theorem isClosed_skeleton (hK : 0 < K) (d : ℕ) : IsClosed (skeleton K d : Set (I^M)) := by
  classical
  have : (skeleton K d : Set (I^M)) = ⋃ Q ∈ (Finset.univ.filter fun Q : Cell M K => dim Q ≤ d),
      cellSet Q := by
    ext x
    rw [mem_skeleton_iff hK]
    simp
  rw [this]
  exact isClosed_biUnion_finset fun Q _ => isClosed_cellSet Q

theorem bdry_subset_skeleton {Q : Cell M K} {d : ℕ} (hd : dim Q = d + 1) :
    bdry Q ⊆ skeleton K d := fun _ hx => by
  have := offGrid_lt_of_mem_bdry hx
  change offGrid K _ ≤ d
  omega

theorem mem_skeleton_card (x : I^M) : x ∈ skeleton K (Fintype.card M) := by
  classical
  change offGrid K x ≤ _
  exact Finset.card_le_univ _

end StableAdams.PLocalPicardGroup.HomotopyExcision.Grid
