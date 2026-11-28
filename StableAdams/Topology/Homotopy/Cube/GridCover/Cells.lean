module

public import StableAdams.Topology.Homotopy.Cube.GridCover.CoordinateCells
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Grid cells of the cube (`finite-cubical-grid-cover-subcomplexes`, part 2)

Cells of `I^r` are tuples of coordinate cells. `box c` is the closed product box, `carrier x` the
cell of `x`, and `x ∈ box c ↔ carrier x ≤ c` in the face order (`mem_box_iff`). For any set `F` of
cells, `realSet F = {x | carrier x ∈ F}`; for face-closed `F` it is the finite union of the closed
boxes of `F` (`realSet_eq_iUnion`), hence closed. A strict face has strictly smaller dimension
(`dim_lt_of_lt`). Each box is parametrized by the cube on its interval coordinates (`psi`), with
`psi y` interior to the box iff `y` is interior to the cube (`carrier_psi_eq_iff`).
-/

noncomputable section

open scoped unitInterval Topology
open Set

namespace StableAdams.SimplicialSpaceRealization.Grid

variable {N : ℕ} (hN : 0 < N)
include hN

theorem odd_iff_lo_lt_hi (a : C1 N) : (a : ℕ) % 2 = 1 ↔ lo N a < hi N a := by
  have hNp := Npos hN
  simp only [lo, hi]
  rw [div_lt_div_iff_of_pos_right hNp, Nat.cast_lt]
  omega

theorem lo_eq_hi_of_even {a : C1 N} (h : ¬ (a : ℕ) % 2 = 1) : lo N a = hi N a := by
  simp only [lo, hi]
  congr 2
  omega

theorem hi_sub_lo_of_odd {a : C1 N} (h : (a : ℕ) % 2 = 1) : hi N a - lo N a = 1 / N := by
  simp only [lo, hi]
  rw [show ((a : ℕ) + 1) / 2 = (a : ℕ) / 2 + 1 by omega]
  push_cast
  ring

theorem piece_eq_of_even {a : C1 N} (h : ¬ (a : ℕ) % 2 = 1) : piece N a = {loI hN a} := by
  ext t
  simp only [piece, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    exact le_antisymm (h2.trans (lo_eq_hi_of_even hN h).symm.le) h1
  · rintro rfl
    exact ⟨le_refl _, lo_le_hi hN a⟩

/-- In the face order on coordinate cells, a cell below an even cell equals it. -/
theorem eq_of_subset_even {a b : C1 N} (hab : piece N a ⊆ piece N b) (hb : ¬ (b : ℕ) % 2 = 1) :
    a = b := by
  apply piece_inj hN
  refine Subset.antisymm hab ?_
  rw [piece_eq_of_even hN hb]
  rintro t rfl
  have hla : loI hN a ∈ piece N a := ⟨le_refl _, lo_le_hi hN a⟩
  have := hab hla
  rw [piece_eq_of_even hN hb] at this
  rw [← this]
  exact hla

theorem eq_of_subset_odd {a b : C1 N} (hab : piece N a ⊆ piece N b) (ha : (a : ℕ) % 2 = 1)
    (hb : (b : ℕ) % 2 = 1) : a = b := by
  apply piece_inj hN
  refine Subset.antisymm hab ?_
  have hla : loI hN a ∈ piece N b := hab ⟨le_refl _, lo_le_hi hN a⟩
  have hha : hiI hN a ∈ piece N b := hab ⟨lo_le_hi hN a, le_refl _⟩
  have e1 := hi_sub_lo_of_odd hN ha
  have e2 := hi_sub_lo_of_odd hN hb
  have h1 : lo N a = lo N b := by
    have := hla.1; have := hha.2
    change lo N b ≤ lo N a at *
    change hi N a ≤ hi N b at *
    linarith
  intro t ht
  exact ⟨h1 ▸ ht.1, by have := ht.2; change (t : ℝ) ≤ hi N b at *; linarith⟩

/-! ### Cells -/

/-- Cells of the grid on `I^r`. -/
abbrev Cell (r N : ℕ) := Fin r → C1 N

/-- The closed box of a cell. -/
def box {r : ℕ} (c : Cell r N) : Set (StableAdams.ArithmeticFractureSquare.Serre.Cube r) := {x | ∀ i, x i ∈ piece N (c i)}

/-- The carrier cell of a point. -/
def carrier {r : ℕ} (x : StableAdams.ArithmeticFractureSquare.Serre.Cube r) : Cell r N := fun i => carrier1 hN (x i)

/-- The face order. -/
def Le {r : ℕ} (c d : Cell r N) : Prop := ∀ i, piece N (c i) ⊆ piece N (d i)

theorem isClosed_box {r : ℕ} (c : Cell r N) : IsClosed (box c) := by
  have : box c = ⋂ i, (fun x : StableAdams.ArithmeticFractureSquare.Serre.Cube r => x i) ⁻¹' piece N (c i) := by
    ext x; simp [box]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_piece _).preimage (continuous_apply i)

theorem mem_box_iff {r : ℕ} (x : StableAdams.ArithmeticFractureSquare.Serre.Cube r) (c : Cell r N) :
    x ∈ box c ↔ Le (carrier hN x) c :=
  forall_congr' fun i => mem_piece_iff hN (x i) (c i)

theorem mem_box_carrier {r : ℕ} (x : StableAdams.ArithmeticFractureSquare.Serre.Cube r) : x ∈ box (carrier hN x) :=
  fun i => mem_piece_carrier1 hN (x i)

theorem Le.trans {r : ℕ} {c d e : Cell r N} (h1 : Le c d) (h2 : Le d e) : Le c e :=
  fun i => (h1 i).trans (h2 i)

/-- Face-closed sets of cells. -/
def DownClosed {r : ℕ} (F : Set (Cell r N)) : Prop := ∀ c ∈ F, ∀ d, Le d c → d ∈ F

/-- The subset of the cube covered by a set of cells. -/
def realSet {r : ℕ} (F : Set (Cell r N)) : Set (StableAdams.ArithmeticFractureSquare.Serre.Cube r) :=
  {x | carrier hN x ∈ F}

theorem realSet_inter {r : ℕ} (F G : Set (Cell r N)) :
    realSet hN (F ∩ G) = realSet hN F ∩ realSet hN G := rfl

theorem realSet_union {r : ℕ} (F G : Set (Cell r N)) :
    realSet hN (F ∪ G) = realSet hN F ∪ realSet hN G := rfl

theorem realSet_eq_iUnion {r : ℕ} {F : Set (Cell r N)} (hF : DownClosed F) :
    realSet hN F = ⋃ c ∈ F, box c := by
  ext x
  simp only [realSet, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro h; exact ⟨_, h, mem_box_carrier hN x⟩
  · rintro ⟨c, hc, hx⟩
    exact hF c hc _ ((mem_box_iff hN x c).1 hx)

theorem isClosed_realSet {r : ℕ} {F : Set (Cell r N)} (hF : DownClosed F) :
    IsClosed (realSet hN F) := by
  rw [realSet_eq_iUnion hN hF]
  exact (Set.toFinite F).isClosed_biUnion fun c _ => isClosed_box hN c


/-! ### Carriers of interval and point cells -/

theorem not_gridPt_between {t : I} {j : ℕ} (h1 : (j : ℝ) / N < t) (h2 : (t : ℝ) < (j + 1) / N) :
    ¬ IsGridPt (N := N) t := by
  have hNp := Npos hN
  rintro ⟨k, hk⟩
  rw [hk, div_lt_div_iff_of_pos_right hNp] at h1 h2
  have : j < k := by exact_mod_cast h1
  have : k < j + 1 := by exact_mod_cast h2
  omega

theorem carrier1_eq_odd_iff (t : I) {b : C1 N} (hb : (b : ℕ) % 2 = 1) :
    carrier1 hN t = b ↔ lo N b < t ∧ (t : ℝ) < hi N b := by
  have hNp := Npos hN
  have hlo : lo N b = (((b : ℕ) / 2 : ℕ) : ℝ) / N := rfl
  have hhi : hi N b = ((((b : ℕ) / 2 : ℕ) : ℝ) + 1) / N := by
    simp only [hi]; rw [show ((b : ℕ) + 1) / 2 = (b : ℕ) / 2 + 1 by omega]; push_cast; ring
  constructor
  · rintro rfl
    have hm := mem_piece_carrier1 hN t
    have hng : ¬ IsGridPt (N := N) t := by
      rw [← carrier1_even_iff hN]; omega
    refine ⟨lt_of_le_of_ne hm.1 fun h => hng ⟨_, by rw [← h, hlo]⟩,
      lt_of_le_of_ne hm.2 fun h => hng ⟨(carrier1 hN t : ℕ) / 2 + 1, by rw [h, hhi]; push_cast; ring⟩⟩
  · rintro ⟨h1, h2⟩
    have hng : ¬ IsGridPt (N := N) t :=
      not_gridPt_between hN (j := (b : ℕ) / 2) (by rw [← hlo]; exact h1) (by rw [← hhi]; exact h2)
    have hcodd : (carrier1 hN t : ℕ) % 2 = 1 := by
      by_contra h; exact hng ((carrier1_even_iff hN t).1 (by omega))
    exact eq_of_subset_odd hN ((mem_piece_iff hN t b).1 ⟨h1.le, h2.le⟩) hcodd hb

theorem carrier1_eq_even_iff (t : I) {b : C1 N} (hb : ¬ (b : ℕ) % 2 = 1) :
    carrier1 hN t = b ↔ t = loI hN b := by
  constructor
  · rintro rfl
    have := mem_piece_carrier1 hN t
    rw [piece_eq_of_even hN hb] at this
    exact this
  · rintro rfl
    have hmem : loI hN b ∈ piece N b := ⟨le_refl _, lo_le_hi hN b⟩
    exact eq_of_subset_even hN ((mem_piece_iff hN _ b).1 hmem) hb

/-! ### Dimension -/

/-- The dimension of a cell: the number of interval coordinates. -/
def dim {r : ℕ} (c : Cell r N) : ℕ := (Finset.univ.filter fun i => (c i : ℕ) % 2 = 1).card

/-- **A strict face has smaller dimension.** -/
theorem dim_lt_of_lt {r : ℕ} {c d : Cell r N} (hle : Le d c) (hne : d ≠ c) : dim d < dim c := by
  apply Finset.card_lt_card
  refine ⟨fun i hi => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hc
    have := eq_of_subset_even hN (hle i) hc
    rw [this] at hi
    exact hc hi
  · apply hne
    funext i
    by_cases hc : (c i : ℕ) % 2 = 1
    · by_cases hd : (d i : ℕ) % 2 = 1
      · exact eq_of_subset_odd hN (hle i) hd hc
      · exfalso
        have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hc⟩)
        exact hd (Finset.mem_filter.1 this).2
    · exact eq_of_subset_even hN (hle i) hc

/-! ### The box parametrization -/

/-- The interval coordinates of a cell. -/
abbrev J {r : ℕ} (c : Cell r N) := {i : Fin r // (c i : ℕ) % 2 = 1}

/-- The affine parametrization of a coordinate piece. -/
def aff (a : C1 N) (τ : I) : I :=
  ⟨lo N a + τ * (hi N a - lo N a), by
    have := lo_nonneg hN a; have := lo_le_hi hN a; have := τ.2.1; nlinarith, by
    have := hi_le_one hN a; have := lo_le_hi hN a; have := τ.2.2; nlinarith⟩

theorem continuous_aff (a : C1 N) : Continuous (aff hN a) :=
  Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

theorem coe_aff (a : C1 N) (τ : I) : (aff hN a τ : ℝ) = lo N a + τ * (hi N a - lo N a) := rfl

/-- The parametrization of a box by the cube on its interval coordinates. -/
def psi {r : ℕ} (c : Cell r N) (y : J c → I) : StableAdams.ArithmeticFractureSquare.Serre.Cube r := fun i =>
  if h : (c i : ℕ) % 2 = 1 then aff hN (c i) (y ⟨i, h⟩) else loI hN (c i)

theorem continuous_psi {r : ℕ} (c : Cell r N) : Continuous (psi hN c) := by
  refine continuous_pi fun i => ?_
  simp only [psi]
  split_ifs with h
  · exact (continuous_aff hN _).comp (continuous_apply _)
  · exact continuous_const

theorem psi_mem_box {r : ℕ} (c : Cell r N) (y : J c → I) : psi hN c y ∈ box c := by
  intro i
  simp only [psi]
  split_ifs with h
  · simp only [piece, mem_ofPred_eq, coe_aff]
    have := lo_le_hi hN (c i); have := (y ⟨i, h⟩).2.1; have := (y ⟨i, h⟩).2.2
    constructor <;> nlinarith
  · exact ⟨le_refl _, lo_le_hi hN _⟩

theorem psi_surj {r : ℕ} (c : Cell r N) {x : StableAdams.ArithmeticFractureSquare.Serre.Cube r} (hx : x ∈ box c) :
    ∃ y, psi hN c y = x := by
  have hNp := Npos hN
  refine ⟨fun j => ⟨((x j : ℝ) - lo N (c j)) / (hi N (c j) - lo N (c j)), ?_, ?_⟩, ?_⟩
  · have := (hx j).1
    have h := (odd_iff_lo_lt_hi hN (c j.1)).1 j.2
    exact div_nonneg (by linarith) (by linarith)
  · have := (hx j).2
    have h := (odd_iff_lo_lt_hi hN (c j.1)).1 j.2
    rw [div_le_one (by linarith)]
    linarith
  · funext i
    simp only [psi]
    split_ifs with h
    · apply Subtype.ext
      rw [coe_aff]
      have h' := (odd_iff_lo_lt_hi hN (c i)).1 h
      rw [div_mul_cancel₀ _ (by linarith : hi N (c i) - lo N (c i) ≠ 0)]
      ring
    · have := piece_eq_of_even hN h
      have hxi := hx i
      rw [this] at hxi
      exact hxi.symm

theorem psi_injective {r : ℕ} (c : Cell r N) : Function.Injective (psi hN c) := by
  intro y y' h
  funext j
  have := congrFun h j.1
  simp only [psi, dite_eq_left j.2] at this
  have h' := (odd_iff_lo_lt_hi hN (c j.1)).1 j.2
  apply Subtype.ext
  have := congrArg Subtype.val this
  rw [coe_aff, coe_aff] at this
  have hne : hi N (c j.1) - lo N (c j.1) ≠ 0 := by linarith
  have := mul_right_cancel₀ hne (add_left_cancel this)
  exact this

/-- **Interior of a box**: `psi y` has carrier `c` iff `y` is interior to the cube. -/
theorem carrier_psi_eq_iff {r : ℕ} (c : Cell r N) (y : J c → I) :
    carrier hN (psi hN c y) = c ↔ ∀ j, 0 < y j ∧ y j < 1 := by
  constructor
  · intro h j
    have hj := congrFun h j.1
    simp only [carrier, psi, dite_eq_left j.2] at hj
    rw [carrier1_eq_odd_iff hN _ j.2, coe_aff] at hj
    have h' := (odd_iff_lo_lt_hi hN (c j.1)).1 j.2
    constructor
    · by_contra hc
      have : (y j : ℝ) = 0 := le_antisymm (not_lt.1 (fun h0 => hc h0)) (y j).2.1
      rw [this] at hj; linarith [hj.1]
    · by_contra hc
      have : (y j : ℝ) = 1 := le_antisymm (y j).2.2 (not_lt.1 (fun h1 => hc h1))
      rw [this] at hj; linarith [hj.2]
  · intro hy
    funext i
    simp only [carrier, psi]
    split_ifs with h
    · rw [carrier1_eq_odd_iff hN _ h, coe_aff]
      have h' := (odd_iff_lo_lt_hi hN (c i)).1 h
      have h1 : (0 : ℝ) < y ⟨i, h⟩ := (hy ⟨i, h⟩).1
      have h2 : (y ⟨i, h⟩ : ℝ) < 1 := (hy ⟨i, h⟩).2
      constructor <;> nlinarith
    · exact (carrier1_eq_even_iff hN _ h).2 rfl

theorem psi_mem_boundary_iff {r : ℕ} (c : Cell r N) (y : J c → I) :
    carrier hN (psi hN c y) ≠ c ↔ y ∈ _root_.Cube.boundary (J c) := by
  rw [Ne, carrier_psi_eq_iff]
  simp only [_root_.Cube.boundary, mem_ofPred_eq, not_forall]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    by_cases h0 : y j = 0
    · exact Or.inl h0
    · right
      apply Subtype.ext
      have h1 : (0 : ℝ) < y j := lt_of_le_of_ne (y j).2.1 (fun e => h0 (Subtype.ext e.symm))
      by_contra hc
      exact hj ⟨h1, lt_of_le_of_ne (y j).2.2 (fun e => hc (by rw [e]))⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, fun h => ?_⟩
    rcases hj with hj | hj <;> rw [hj] at h
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ h.2

end StableAdams.SimplicialSpaceRealization.Grid
