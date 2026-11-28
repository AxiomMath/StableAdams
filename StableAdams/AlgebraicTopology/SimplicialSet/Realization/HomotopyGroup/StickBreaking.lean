module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The stick-breaking map `Iⁿ → Δⁿ`

`sb y` has barycentric coordinates `(1 - y₀, y₀(1 - y₁), y₀y₁(1 - y₂), …, y₀⋯yₙ₋₁)`. It is a
continuous surjection, it sends exactly the boundary of the cube to the boundary of the simplex,
and it is injective on the interior of the cube. Splitting the last coordinate realises the
last-direction cube concatenation inside a 2-dimensional face of `Δⁿ⁺¹`, which is what makes
the induced singular-to-cubical comparison an anti-isomorphism
(`StableAdams.ArithmeticFractureSquare.SimplicialModel.CubeComparison`).
-/

open Set Topology unitInterval

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

namespace StickBreaking

variable {n : ℕ}

/-- The cube coordinates extended by `0` beyond `n`. -/
noncomputable def Y (y : Fin n → I) (i : ℕ) : ℝ := if h : i < n then (y ⟨i, h⟩ : ℝ) else 0

/-- Partial products of the coordinates. -/
noncomputable def P (y : Fin n → I) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, Y y i

/-- The `k`-th barycentric coordinate of `sb y`. -/
noncomputable def coord (y : Fin n → I) (k : ℕ) : ℝ := P y k * (1 - Y y k)

lemma Y_of_lt (y : Fin n → I) {i : ℕ} (h : i < n) : Y y i = y ⟨i, h⟩ := by simp [Y, h]

lemma Y_of_ge (y : Fin n → I) {i : ℕ} (h : n ≤ i) : Y y i = 0 := by
  simp [Y, show ¬ i < n by omega]

lemma Y_nonneg (y : Fin n → I) (i : ℕ) : 0 ≤ Y y i := by
  unfold Y; split_ifs
  · exact (y _).2.1
  · exact le_rfl

lemma Y_le_one (y : Fin n → I) (i : ℕ) : Y y i ≤ 1 := by
  unfold Y; split_ifs
  · exact (y _).2.2
  · exact zero_le_one

lemma P_zero (y : Fin n → I) : P y 0 = 1 := Finset.prod_range_zero _

lemma P_succ (y : Fin n → I) (k : ℕ) : P y (k + 1) = P y k * Y y k := Finset.prod_range_succ _ _

lemma P_nonneg (y : Fin n → I) (k : ℕ) : 0 ≤ P y k :=
  Finset.prod_nonneg fun i _ => Y_nonneg y i

lemma coord_nonneg (y : Fin n → I) (k : ℕ) : 0 ≤ coord y k :=
  mul_nonneg (P_nonneg y k) (sub_nonneg.2 (Y_le_one y k))

lemma sum_coord (y : Fin n → I) (K : ℕ) : ∑ k ∈ Finset.range K, coord y k = 1 - P y K := by
  induction K with
  | zero => simp [P_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, P_succ, coord]
    ring

lemma P_n_succ (y : Fin n → I) : P y (n + 1) = 0 := by
  rw [P_succ, Y_of_ge y le_rfl, mul_zero]

/-- The stick-breaking map. -/
noncomputable def sb (y : Fin n → I) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun k => coord y k, fun k => coord_nonneg y k, by
    rw [Fin.sum_univ_eq_sum_range (fun k => coord y k), sum_coord, P_n_succ, sub_zero]⟩

@[simp] lemma sb_apply (y : Fin n → I) (k : Fin (n + 1)) : (sb y).1 k = coord y k := rfl

lemma continuous_Y (i : ℕ) : Continuous fun y : Fin n → I => Y y i := by
  unfold Y
  by_cases h : i < n
  · simp only [h, dite_true]
    exact continuous_subtype_val.comp (continuous_apply _)
  · simp only [h, dite_false]
    exact continuous_const

lemma continuous_P (k : ℕ) : Continuous fun y : Fin n → I => P y k :=
  continuous_finsetProd _ fun i _ => continuous_Y i

lemma continuous_coord (k : ℕ) : Continuous fun y : Fin n → I => coord y k :=
  (continuous_P k).mul (continuous_const.sub (continuous_Y k))

lemma continuous_sb : Continuous (sb : (Fin n → I) → stdSimplex ℝ (Fin (n + 1))) := by
  unfold sb
  exact Continuous.subtype_mk (continuous_pi fun k : Fin (n + 1) => continuous_coord (k : ℕ)) _

/-- The stick-breaking map, bundled. -/
noncomputable def sbC (n : ℕ) : C(Fin n → I, stdSimplex ℝ (Fin (n + 1))) := ⟨sb, continuous_sb⟩

lemma P_eq_zero_iff (y : Fin n → I) (k : ℕ) : P y k = 0 ↔ ∃ i < k, Y y i = 0 := by
  unfold P
  rw [Finset.prod_eq_zero_iff]
  simp

/-- `sb` sends exactly the boundary of the cube to the boundary of the simplex. -/
lemma sb_mem_boundary_iff (y : Fin n → I) :
    (∃ j : Fin (n + 1), (sb y).1 j = 0) ↔ y ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨j, hj⟩
    rw [sb_apply, coord, mul_eq_zero] at hj
    rcases hj with hj | hj
    · obtain ⟨i, hi, hi0⟩ := (P_eq_zero_iff y j).1 hj
      have hin : i < n := by omega
      rw [Y_of_lt y hin] at hi0
      exact ⟨⟨i, hin⟩, Or.inl (Subtype.ext hi0)⟩
    · have hY : Y y j = 1 := by linarith
      by_cases hjn : (j : ℕ) < n
      · rw [Y_of_lt y hjn] at hY
        exact ⟨⟨j, hjn⟩, Or.inr (Subtype.ext hY)⟩
      · rw [Y_of_ge y (by omega)] at hY
        exact absurd hY zero_ne_one
  · rintro ⟨i, hi | hi⟩
    · refine ⟨Fin.last n, ?_⟩
      rw [sb_apply, coord]
      have : P y n = 0 := (P_eq_zero_iff y n).2 ⟨i, i.2, by
        rw [Y_of_lt y i.2]; exact congrArg Subtype.val hi⟩
      simp [this]
    · refine ⟨i.castSucc, ?_⟩
      rw [sb_apply, coord]
      have : Y y (i.castSucc : ℕ) = 1 := by
        rw [Fin.val_castSucc, Y_of_lt y i.2]; exact congrArg Subtype.val hi
      rw [Fin.val_castSucc] at this ⊢
      rw [this, sub_self, mul_zero]

lemma P_pos_of_interior (y : Fin n → I) (hy : y ∉ Cube.boundary (Fin n)) {k : ℕ} (hk : k ≤ n) :
    0 < P y k := by
  refine lt_of_le_of_ne (P_nonneg y k) (Ne.symm fun h => hy ?_)
  obtain ⟨i, hi, hi0⟩ := (P_eq_zero_iff y k).1 h
  have hin : i < n := by omega
  rw [Y_of_lt y hin] at hi0
  exact ⟨⟨i, hin⟩, Or.inl (Subtype.ext hi0)⟩

lemma P_eq_of_sb_eq {y y' : Fin n → I} (h : sb y = sb y') {k : ℕ} (hk : k ≤ n + 1) :
    P y k = P y' k := by
  have hs : ∑ j ∈ Finset.range k, coord y j = ∑ j ∈ Finset.range k, coord y' j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n + 1 := by rw [Finset.mem_range] at hj; omega
    exact congrFun (congrArg Subtype.val h) ⟨j, hj'⟩
  rw [sum_coord, sum_coord] at hs
  linarith

/-- `sb` is injective on the interior of the cube. -/
lemma sb_injective_interior {y y' : Fin n → I} (hy : y ∉ Cube.boundary (Fin n))
    (h : sb y = sb y') : y = y' := by
  funext i
  have h0 := P_eq_of_sb_eq h (k := i) (by omega)
  have h1 := P_eq_of_sb_eq h (k := i + 1) (by omega)
  rw [P_succ, P_succ, h0, Y_of_lt y i.2, Y_of_lt y' i.2] at h1
  have hpos : P y' i ≠ 0 := by
    rw [← h0]; exact (P_pos_of_interior y hy (by omega)).ne'
  exact Subtype.ext (mul_left_cancel₀ hpos h1)

/-- The fibres of `sb`: two points with the same image are equal or both on the boundary. -/
lemma sb_fibre {y y' : Fin n → I} (h : sb y = sb y') :
    y = y' ∨ (y ∈ Cube.boundary (Fin n) ∧ y' ∈ Cube.boundary (Fin n)) := by
  by_cases hy : y ∈ Cube.boundary (Fin n)
  · refine Or.inr ⟨hy, ?_⟩
    rw [← sb_mem_boundary_iff, ← h, sb_mem_boundary_iff]; exact hy
  · exact Or.inl (sb_injective_interior hy h)

section Surjective

variable (z : stdSimplex ℝ (Fin (n + 1)))

/-- Coordinates of a simplex point extended by `0`. -/
noncomputable def Z (j : ℕ) : ℝ := if h : j < n + 1 then z.1 ⟨j, h⟩ else 0

/-- The tail sums. -/
noncomputable def R (k : ℕ) : ℝ := 1 - ∑ j ∈ Finset.range k, Z z j

lemma Z_nonneg (j : ℕ) : 0 ≤ Z z j := by
  unfold Z; split_ifs
  · exact z.2.1 _
  · exact le_rfl

lemma sum_Z : ∑ j ∈ Finset.range (n + 1), Z z j = 1 := by
  rw [← z.2.2, ← Fin.sum_univ_eq_sum_range (fun j => Z z j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Z, j.2]

lemma R_succ (k : ℕ) : R z (k + 1) = R z k - Z z k := by
  unfold R; rw [Finset.sum_range_succ]; ring

lemma R_nonneg {k : ℕ} (hk : k ≤ n + 1) : 0 ≤ R z k := by
  unfold R
  have : ∑ j ∈ Finset.range k, Z z j ≤ ∑ j ∈ Finset.range (n + 1), Z z j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk)
      fun j _ _ => Z_nonneg z j
  rw [sum_Z] at this
  linarith

/-- The cube coordinates of the preimage. -/
noncomputable def yv (i : ℕ) : ℝ := if R z i = 0 then 0 else R z (i + 1) / R z i

lemma yv_mem {i : ℕ} (hi : i < n) : yv z i ∈ I := by
  unfold yv
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have h0 := R_nonneg z (k := i) (by omega)
    have h1 := R_nonneg z (k := i + 1) (by omega)
    have hpos : 0 < R z i := lt_of_le_of_ne h0 (Ne.symm h)
    refine ⟨div_nonneg h1 h0, (div_le_one hpos).2 ?_⟩
    rw [R_succ]; linarith [Z_nonneg z i]

/-- The preimage. -/
noncomputable def pre : Fin n → I := fun i => ⟨yv z i, yv_mem z i.2⟩

lemma P_pre {k : ℕ} (hk : k ≤ n) : P (pre z) k = R z k := by
  induction k with
  | zero => rw [P_zero]; simp [R]
  | succ k ih =>
    rw [P_succ, ih (by omega), Y_of_lt _ (by omega)]
    change R z k * yv z k = R z (k + 1)
    unfold yv
    split_ifs with h
    · have h1 := R_nonneg z (k := k + 1) (by omega)
      rw [R_succ, h] at h1 ⊢
      linarith [Z_nonneg z k]
    · field_simp

lemma sb_pre : sb (pre z) = z := by
  apply Subtype.ext
  funext ⟨k, hk⟩
  change coord (pre z) k = z.1 ⟨k, hk⟩
  have hZ : Z z k = z.1 ⟨k, hk⟩ := by simp [Z, hk]
  rw [← hZ, coord]
  by_cases hkn : k < n
  · rw [P_pre z hkn.le, Y_of_lt _ hkn]
    change R z k * (1 - yv z k) = Z z k
    unfold yv
    split_ifs with h
    · have h1 := R_nonneg z (k := k + 1) (by omega)
      rw [R_succ, h] at h1
      have := Z_nonneg z k
      rw [h]; linarith
    · have := R_succ z k
      field_simp
      linarith
  · have hk' : k = n := by omega
    subst hk'
    rw [P_pre z le_rfl, Y_of_ge _ le_rfl, sub_zero, mul_one]
    unfold R
    have := sum_Z z
    rw [Finset.sum_range_succ] at this
    linarith

end Surjective

lemma sb_surjective : Function.Surjective (sb : (Fin n → I) → stdSimplex ℝ (Fin (n + 1))) :=
  fun z => ⟨pre z, sb_pre z⟩

/-! ### The last coordinate -/

lemma Y_update_last {m : ℕ} (y : Fin (m + 1) → I) (s : I) {i : ℕ} (hi : i < m) :
    Y (Function.update y (Fin.last m) s) i = Y y i := by
  rw [Y_of_lt _ (by omega), Y_of_lt _ (by omega), Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma P_update_last {m : ℕ} (y : Fin (m + 1) → I) (s : I) {k : ℕ} (hk : k ≤ m) :
    P (Function.update y (Fin.last m) s) k = P y k :=
  Finset.prod_congr rfl fun i hi => Y_update_last y s (by rw [Finset.mem_range] at hi; omega)

lemma coord_update_last {m : ℕ} (y : Fin (m + 1) → I) (s : I) {k : ℕ} (hk : k < m) :
    coord (Function.update y (Fin.last m) s) k = coord y k := by
  rw [coord, coord, P_update_last y s hk.le, Y_update_last y s hk]

lemma coord_at_last {m : ℕ} (y : Fin (m + 1) → I) :
    coord y m = P y m * (1 - (y (Fin.last m) : ℝ)) := by
  rw [coord, Y_of_lt y (Nat.lt_succ_self m)]; rfl

lemma coord_at_succ_last {m : ℕ} (y : Fin (m + 1) → I) :
    coord y (m + 1) = P y m * (y (Fin.last m) : ℝ) := by
  rw [coord, P_succ, Y_of_ge y le_rfl, Y_of_lt y (Nat.lt_succ_self m), sub_zero, mul_one]; rfl

end StickBreaking

end StableAdams.ArithmeticFractureSquare.SimplicialModel
