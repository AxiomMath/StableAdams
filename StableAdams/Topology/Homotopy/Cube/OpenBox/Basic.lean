/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of https://github.com/Vilin97/lean-pool.
-/

module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy
namespace StableAdams.CubicalRelativeHomotopy

namespace Cube

abbrev boundary := _root_.Cube.boundary
abbrev splitAt {N : Type*} [DecidableEq N] (i : N) := _root_.Cube.splitAt i

/-- `Cube.boundaryJar (n + 1) = ∂Iⁿ × I ∪ Iⁿ × {0} ⊆ Iⁿ⁺¹` -/
def boundaryJar (n : ℕ) : Set (I^ Fin n) :=
  match n with
  | 0 => ∅
  | _ + 1 => {y | (∃ i, y i = 0 ∨ y i = 1) ∧
      (y (Fin.last _) = 1 → ∃ i < Fin.last _, y i = 0 ∨ y i = 1) }

/-- `Cube.boundaryLid (n + 1) = Iⁿ × {1} ⊆ Iⁿ⁺¹` -/
def boundaryLid (n : ℕ) : Set (I^ Fin n) :=
  match n with
  | 0 => ∅
  | _ + 1 => {y | y (Fin.last _) = 1}

/-- `«term∂I^_»` -/
scoped[StableAdams.CubicalRelativeHomotopy] notation "∂I^" n => Cube.boundary (Fin n)
/-- `«term⊔I^_»` -/
scoped[StableAdams.CubicalRelativeHomotopy] notation "⊔I^" n => Cube.boundaryJar n

instance isEmpty_boundary_zero : IsEmpty (∂I^0) :=
  Set.isEmpty_coe_sort.mpr <| Set.subset_empty_iff.mp fun _ ⟨i, _⟩ ↦ isEmptyElim i
instance isEmpty_boundaryJar_zero : IsEmpty (⊔I^0) := by
  rw [Set.isEmpty_coe_sort]; rfl

lemma boundaryJar_subset_boundary (n : ℕ) : (⊔I^n) ⊆ (∂I^n) :=
  match n with
  | 0 => fun y hy ↦ isEmptyElim (⟨y, hy⟩ : ⊔I^0)
  | _ + 1 => fun _ ⟨hy1, _⟩ ↦ hy1

lemma mem_boundaryJar_of_lt_last {n : ℕ} (y : I^(Fin (n + 1)))
    (hy : ∃ i < Fin.last _, y i = 0 ∨ y i = 1) : y ∈ ⊔I^(n+1) := by
  obtain ⟨i, ⟨hi, hyi⟩⟩ := hy
  constructor
  · exact ⟨i, hyi⟩
  · intro _; exact ⟨i, ⟨hi, hyi⟩⟩

lemma mem_boundaryJar_of_exists_eq_zero {n : ℕ} (y : I^Fin n)
    (hy : ∃ i, y i = 0) : y ∈ ⊔I^n :=
  match n with
  | 0 => isEmptyElim hy.choose
  | n + 1 => by
      obtain ⟨i, hi⟩ := hy
      constructor
      · use i; left; exact hi
      · intro hn1
        by_cases h : i = Fin.last _
        · rw [← h] at hn1; exfalso; exact (by norm_num : (1 : I) ≠ 0) (hn1.symm.trans hi)
        · use i; exact ⟨Fin.lt_last_iff_ne_last.mpr h, Or.inl hi⟩

lemma mem_boundaryLid_or_mem_boundaryJar_of_mem_boundary {n : ℕ} (y : I^Fin n)
    (hy : y ∈ ∂I^n) : y ∈ Cube.boundaryLid n ∨ y ∈ ⊔I^n :=
  match n with
  | 0 => isEmptyElim (⟨y, hy⟩ : ∂I^0)
  | n + 1 => by
      by_cases hyn : y (Fin.last _) = 1
      · left; exact hyn
      · right
        constructor
        · exact hy
        · intro hyn'; exfalso; exact hyn hyn'

/-- `⊔I^1 = {0}` is a singleton -/
instance uniqueBoundaryJarOne : Unique (⊔I^1) where
  default := ⟨0,
    ⟨ by use 0; simp only [Pi.zero_apply, zero_ne_one, or_false],
      by intro h; simp only [Pi.zero_apply, zero_ne_one] at h ⟩ ⟩
  uniq := fun ⟨y, ⟨⟨i, hi⟩, hy2⟩⟩ ↦ by
    ext j
    have : Unique (Fin 1) := by infer_instance
    have iz : i = 0 := Subsingleton.eq_zero i
    have jz : j = 0 := Subsingleton.eq_zero j
    rw [iz] at hi
    obtain h0 | h1 := hi
    all_goals simp only [Pi.zero_apply, Set.Icc.coe_zero, Set.Icc.coe_eq_zero]; rw [jz]
    · exact h0
    · exfalso; obtain ⟨k, hk⟩ := hy2 h1; exact Nat.not_succ_le_zero k hk.left

/-- `homeoNeqLast` -/
def homeoNeqLast {n : ℕ} : (I^ Fin n) ≃ₜ I^{ j : Fin (n + 1) // j ≠ Fin.last _ } :=
  Homeomorph.piCongr
    { toFun i := ⟨i.castSucc, by
        simp_all ⟩
      invFun i := ⟨i, by
        have := i.2
        simp only [ne_eq] at this
        exact Fin.lt_last_iff_ne_last.mpr this ⟩
      left_inv i := by simp only [Fin.val_castSucc, Fin.eta]
      right_inv i := by simp only [ne_eq, Fin.castSucc_mk, Fin.eta, Subtype.coe_eta] }
    fun _ ↦ Homeomorph.refl _

/-- A homeomorphism that sends `(y₀, y₁, …, yₙ₋₁, yₙ)` to `(yₙ, (y₀, y₁, …, yₙ₋₁))` -/
def splitAtLast {n : ℕ} : (I^ Fin (n + 1)) ≃ₜ I × (I^ Fin n) :=
  splitAt (Fin.last _) |>.trans <|
    Homeomorph.prodCongr (Homeomorph.refl _) homeoNeqLast.symm

/-- A homeomorphism that sends `(y₀, y₁, …, yₙ₋₁, yₙ)` to `((y₀, y₁, …, yₙ₋₁), yₙ)` -/
def splitAtLastComm {n : ℕ} : (I^ Fin (n + 1)) ≃ₜ (I^ Fin n) × I :=
  splitAtLast.trans <| Homeomorph.prodComm I (I^ Fin n)

lemma splitAtLast_fst_eq {n : ℕ} (y : I^Fin (n + 1)) :
    (splitAtLast y).fst = y (Fin.last n) := by
  simp only [splitAtLast, ne_eq, Homeomorph.trans_apply, Homeomorph.funSplitAt_apply,
    Homeomorph.coe_prodCongr, Homeomorph.refl_apply, Prod.map_apply, id_eq]

lemma splitAtLastComm_snd_eq {n : ℕ} (y : I^Fin (n + 1)) :
    (splitAtLastComm y).snd = y (Fin.last n) := by
  simp only [splitAtLastComm, splitAtLast, ne_eq, Homeomorph.trans_apply,
    Homeomorph.funSplitAt_apply, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, Prod.map_apply, id_eq, Homeomorph.coe_prodComm, Prod.swap_prod_mk]

lemma splitAtLast_snd_eq {n : ℕ} (y : I^Fin (n + 1)) :
    (splitAtLast y).snd = (splitAtLastComm y).fst := by
  simp only [splitAtLast, ne_eq, Homeomorph.trans_apply, Homeomorph.funSplitAt_apply,
    Homeomorph.coe_prodCongr, Homeomorph.refl_apply, Prod.map_apply, id_eq,
    splitAtLastComm, Homeomorph.coe_prodComm, Prod.swap_prod_mk]

lemma splitAtLast_snd_apply_eq {n : ℕ} (y : I^Fin (n + 1)) (i : Fin n) :
    (splitAtLast y).snd i = y i.castSucc := by
  simp only [splitAtLast, ne_eq, homeoNeqLast, Homeomorph.trans_apply,
    Homeomorph.funSplitAt_apply, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, Prod.map_apply, id_eq]
  rfl

/-- `y ∈ ⊔I^(n+1)` if and only if either `y` is on the bottom face,
or its first `n` coordinates constitute a point in `∂I^n`.
Note that `(splitAtLast y).fst` is the last (`n`-th) coordinate. -/
lemma mem_boundaryJar_iff_splitAtLast {n : ℕ} {y : I^Fin (n + 1)} :
    y ∈ (⊔I^(n+1)) ↔ (splitAtLast y).fst = 0 ∨ (splitAtLast y).snd ∈ ∂I^n := by
  constructor
  · intro hy
    simp only [splitAtLast, ne_eq, Homeomorph.trans_apply, Homeomorph.funSplitAt_apply,
      Homeomorph.coe_prodCongr, Homeomorph.refl_apply, Prod.map_apply, id_eq]
    by_cases h0 : y (Fin.last n) = 0
    · left; exact h0
    · right
      by_cases h1 : y (Fin.last n) = 1
      · have := hy.right h1
        obtain ⟨i, hi, h⟩ := hy.right h1
        use ⟨i, hi⟩
        rcases h with h | h
        · left; change (homeoNeqLast.invFun _) _ = 0; simpa [homeoNeqLast]
        · right; change (homeoNeqLast.invFun _) _ = 1; simpa [homeoNeqLast]
      · obtain ⟨i, h⟩ := hy.left
        have : i ≠ (Fin.last n) := fun hn ↦ by
          rw [hn] at h; rcases h with h | h; exacts [h0 h, h1 h]
        use ⟨i.val, Fin.lt_last_iff_ne_last.mpr this⟩
        rcases h with h | h
        · left; change (homeoNeqLast.invFun _) _ = 0; simpa [homeoNeqLast]
        · right; change (homeoNeqLast.invFun _) _ = 1; simpa [homeoNeqLast]
  · intro hy
    rcases hy with hy | ⟨i, hi⟩
    · rw [splitAtLast_fst_eq] at hy
      apply mem_boundaryJar_of_exists_eq_zero
      use Fin.last n
    · rw [splitAtLast_snd_apply_eq] at hi
      constructor
      · use i.castSucc
      · intro hyn
        use i.castSucc
        exact ⟨Fin.castSucc_lt_last i, hi⟩

/-- The inclusion from the n-dimensional cube to the top face of the (n+1)-dimensional cube,
mapping (y₀, y₁, …, yₙ₋₁) to (y₀, y₁, …, yₙ₋₁, 1).
(Although `1` appears first in this definition, it is actually the last coordinate
in `(I^ Fin (n + 1))`, due to `Cube.insertAt`). -/
def inclToTop {n : ℕ} : C(I^ Fin n, I^ Fin (n + 1)) where
  toFun y := splitAtLast.symm ⟨1, y⟩
  continuous_toFun := splitAtLast.symm.continuous.comp <|
    Continuous.prodMk continuous_const continuous_id

namespace inclToTop

/-- (y, 1) is in the `boundary`. -/
lemma mem_boundary {n : ℕ} (y : I^Fin n) : inclToTop y ∈ ∂I^(n + 1) := by
  use Fin.last _
  right
  simp only [inclToTop, splitAtLast, ne_eq, Homeomorph.symm_trans_apply,
    Homeomorph.prodCongr_symm, Homeomorph.refl_symm, Homeomorph.symm_symm, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, Prod.map_apply, id_eq, ContinuousMap.coe_mk,
    Homeomorph.funSplitAt_symm_apply, ↓reduceDIte]

/-- If y is in the `boundary`, then (y, 1) is in the `boundaryJar`. -/
lemma mem_boundaryJar_of {n : ℕ} {y : I^Fin n}
    (hy : y ∈ ∂I^n) : inclToTop y ∈ ⊔I^(n + 1) := by
  obtain ⟨i, hi⟩ := hy
  simp only [inclToTop, ContinuousMap.coe_mk]
  constructor
  · use Fin.last _        -- the n-th coordinate of (y, 1) is 1
    simp only [splitAtLast, ne_eq, Homeomorph.symm_trans_apply,
    Homeomorph.prodCongr_symm, Homeomorph.refl_symm, Homeomorph.symm_symm, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, Prod.map_apply, id_eq, Homeomorph.funSplitAt_symm_apply, ↓reduceDIte,
    one_ne_zero, or_true]
  · intro _
    use i.castSucc         -- the i-th coordinate of (y, 1) is 0 or 1, where i < n
    constructor
    · simp only [Fin.castSucc_lt_last]
    · simpa only [splitAtLast, ne_eq, homeoNeqLast, Fin.coe_eq_castSucc,
      Homeomorph.symm_trans_apply, Homeomorph.prodCongr_symm, Homeomorph.refl_symm,
      Homeomorph.symm_symm, Homeomorph.coe_prodCongr, Homeomorph.refl_apply, Prod.map_apply, id_eq,
      Homeomorph.funSplitAt_symm_apply, Fin.natCast_eq_last, Fin.castSucc_ne_last, ↓reduceDIte,
      Homeomorph.piCongr_apply, Equiv.coe_fn_symm_mk, Fin.val_castSucc, Fin.eta]

end inclToTop

lemma splitAtLast_inclToTop_eq {n : ℕ} {y : I^Fin n} :
    splitAtLast (inclToTop y) = ⟨1, y⟩ := by
  simp only [splitAtLast, ne_eq, inclToTop, Homeomorph.symm_trans_apply,
    Homeomorph.prodCongr_symm, Homeomorph.refl_symm, Homeomorph.symm_symm, Homeomorph.coe_prodCongr,
    Homeomorph.refl_apply, Prod.map_apply, id_eq, ContinuousMap.coe_mk, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]


end Cube
end StableAdams.CubicalRelativeHomotopy
