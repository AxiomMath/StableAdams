module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.ExtensionByZero
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rectangular value matrices

Finitely supported `ℕ × ℕ` matrices (the value representation used for the unitary category `𝒰`), now with
rectangular supports, conjugate transposes and rectangular block sums. These are the algebraic inputs for the
localization `S⁻¹𝒰`.

* `RS r c A`: `A` vanishes outside `[0, r) × [0, c)`;
* `ctV A`: the conjugate transpose; **`ctV_mmV`** (`(AB)* = B* A*`), `ctV_ctV`, `ctV_add`, `ctV_idV`,
  **`ctV_sigV`** (`σ_{i,j}* = σ_{j,i}`);
* **`mmV_assoc`**, `mmV_add_left`, `mmV_add_right`, `mmV_zero_left`, `mmV_zero_right`;
* `mmV_idV_left`, `mmV_idV_right` (under support hypotheses), `RS_mmV`;
* `blk2 r c A B`: the rectangular block sum (`blk i = blk2 i i`), with **`mmV_blk2`** (block multiplication),
  `ctV_blk2`, `blk2_add`, `blk2_zero`, **`blk2_assoc`**, `idV_add_eq_blk2`, `blk2_zero_left`, `blk2_zero_right`,
  `RS_blk2`;
* **`sigV_mmV_blk2`**: the rectangular naturality of the block transposition,
  `σ_{r',r} (A ⊕ B) = (B ⊕ A) σ_{c',c}`.
-/

noncomputable section

open Finset

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.Graded

/-- `A` vanishes outside `[0, r) × [0, c)`. -/
def RS (r c : ℕ) (A : ℕ → ℕ → ℂ) : Prop := ∀ k l, (r ≤ k ∨ c ≤ l) → A k l = 0

/-- The conjugate transpose. -/
def ctV (A : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun k l => star (A l k)

theorem ctV_ctV (A : ℕ → ℕ → ℂ) : ctV (ctV A) = A := by
  funext k l; simp [ctV]

theorem ctV_add (A B : ℕ → ℕ → ℂ) : ctV (A + B) = ctV A + ctV B := by
  funext k l; simp [ctV]

theorem ctV_zero : ctV (0 : ℕ → ℕ → ℂ) = 0 := by
  funext k l; simp [ctV]

theorem ctV_mmV (N : ℕ) (A B : ℕ → ℕ → ℂ) : ctV (mmV N A B) = mmV N (ctV B) (ctV A) := by
  funext k l
  simp only [ctV, mmV, star_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ctV_idV (N : ℕ) : ctV (idV N) = idV N := by
  funext k l
  simp only [ctV, idV]
  by_cases h : l = k
  · subst h; split_ifs <;> simp
  · rw [ite_eq_right (fun e => h e.1), ite_eq_right (fun e => h e.1.symm)]; simp

theorem RS_ctV {r c : ℕ} {A : ℕ → ℕ → ℂ} (h : RS r c A) : RS c r (ctV A) := fun k l hkl => by
  simp only [ctV]; rw [h l k (by omega), star_zero]

theorem mmV_assoc (N M : ℕ) (A B C : ℕ → ℕ → ℂ) : mmV N (mmV M A B) C = mmV M A (mmV N B C) := by
  funext k l
  simp only [mmV, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mmV_add_left (N : ℕ) (A B C : ℕ → ℕ → ℂ) : mmV N (A + B) C = mmV N A C + mmV N B C := by
  funext k l; simp [mmV, add_mul, Finset.sum_add_distrib]

theorem mmV_add_right (N : ℕ) (A B C : ℕ → ℕ → ℂ) : mmV N A (B + C) = mmV N A B + mmV N A C := by
  funext k l; simp [mmV, mul_add, Finset.sum_add_distrib]

theorem mmV_zero_left (N : ℕ) (A : ℕ → ℕ → ℂ) : mmV N 0 A = 0 := by
  funext k l; simp [mmV]

theorem mmV_zero_right (N : ℕ) (A : ℕ → ℕ → ℂ) : mmV N A 0 = 0 := by
  funext k l; simp [mmV]

theorem mmV_congr_size {N N' : ℕ} (h : N = N') (A B : ℕ → ℕ → ℂ) : mmV N A B = mmV N' A B := by
  subst h; rfl

theorem mmV_idV_right {N c : ℕ} {A : ℕ → ℕ → ℂ} (hA : ∀ k l, c ≤ l → A k l = 0) (hc : c ≤ N) :
    mmV N A (idV c) = A := by
  funext k l
  simp only [mmV, idV, mul_ite, mul_one, mul_zero]
  by_cases hl : l < c
  · rw [Finset.sum_eq_single l]
    · rw [ite_eq_left ⟨rfl, hl⟩]
    · intro s _ hs; rw [ite_eq_right (fun e => hs e.1)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [hA k l (by omega)]
    exact Finset.sum_eq_zero fun s _ => ite_eq_right (fun e : s = l ∧ s < c => hl (e.1 ▸ e.2))

theorem mmV_idV_left {N c : ℕ} {B : ℕ → ℕ → ℂ} (hB : ∀ k l, c ≤ k → B k l = 0) (hc : c ≤ N) :
    mmV N (idV c) B = B := by
  funext k l
  simp only [mmV, idV, ite_mul, one_mul, zero_mul]
  by_cases hk : k < c
  · rw [Finset.sum_eq_single k]
    · rw [ite_eq_left ⟨rfl, hk⟩]
    · intro s _ hs; rw [ite_eq_right (fun e => hs e.1.symm)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [hB k l (by omega)]
    exact Finset.sum_eq_zero fun s _ => ite_eq_right (fun e : k = s ∧ k < c => hk e.2)

theorem RS_mmV {N r c : ℕ} {A B : ℕ → ℕ → ℂ} (hA : ∀ k l, r ≤ k → A k l = 0)
    (hB : ∀ k l, c ≤ l → B k l = 0) : RS r c (mmV N A B) := fun k l h => by
  simp only [mmV]
  refine Finset.sum_eq_zero fun s _ => ?_
  rcases h with h | h
  · rw [hA k s h, zero_mul]
  · rw [hB s l h, mul_zero]

theorem RS_add {r c : ℕ} {A B : ℕ → ℕ → ℂ} (hA : RS r c A) (hB : RS r c B) : RS r c (A + B) :=
  fun k l h => by simp [hA k l h, hB k l h]

theorem RS_zero (r c : ℕ) : RS r c 0 := fun _ _ _ => rfl

theorem RS_idV (N : ℕ) : RS N N (idV N) := fun k l h => by
  simp only [idV]; rw [ite_eq_right]; omega

theorem RS_mono {r c r' c' : ℕ} {A : ℕ → ℕ → ℂ} (h : RS r c A) (hr : r ≤ r') (hc : c ≤ c') : RS r' c' A :=
  fun k l hkl => h k l (by omega)

/-! ### Rectangular block sums -/

/-- The rectangular block sum: `A` on `[0, r) × [0, c)`, `B` shifted by `(r, c)`. -/
def blk2 (r c : ℕ) (A B : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun k l =>
  if k < r then (if l < c then A k l else 0) else (if l < c then 0 else B (k - r) (l - c))

theorem blk_eq_blk2 (i : ℕ) (A B : ℕ → ℕ → ℂ) : blk i A B = blk2 i i A B := rfl

theorem RS_blk2 {r c r' c' : ℕ} {A B : ℕ → ℕ → ℂ} (hA : RS r c A) (hB : RS r' c' B) :
    RS (r + r') (c + c') (blk2 r c A B) := fun k l h => by
  simp only [blk2]
  split_ifs <;> first | rfl | (exact hA _ _ (by omega)) | (exact hB _ _ (by omega))

theorem ctV_blk2 (r c : ℕ) (A B : ℕ → ℕ → ℂ) : ctV (blk2 r c A B) = blk2 c r (ctV A) (ctV B) := by
  funext k l
  simp only [ctV, blk2]
  split_ifs <;> simp

theorem blk2_add (r c : ℕ) (A B A' B' : ℕ → ℕ → ℂ) :
    blk2 r c (A + A') (B + B') = blk2 r c A B + blk2 r c A' B' := by
  funext k l
  simp only [blk2, Pi.add_apply]
  split_ifs <;> simp

theorem blk2_zero (r c : ℕ) : blk2 r c (0 : ℕ → ℕ → ℂ) 0 = 0 := by
  funext k l
  simp only [blk2, Pi.zero_apply]
  split_ifs <;> rfl

theorem blk2_assoc (r c r' c' : ℕ) (A B C : ℕ → ℕ → ℂ) :
    blk2 (r + r') (c + c') (blk2 r c A B) C = blk2 r c A (blk2 r' c' B C) := by
  funext k l
  simp only [blk2]
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega) |
    (exact hA _ _ (by omega)) | (exact (hA _ _ (by omega)).symm) |
    (exact hB _ _ (by omega)) | (exact (hB _ _ (by omega)).symm)

theorem blk2_zero_left (A B : ℕ → ℕ → ℂ) : blk2 0 0 A B = B := by
  funext k l; simp [blk2]

theorem blk2_zero_right {r c : ℕ} {A : ℕ → ℕ → ℂ} (hA : RS r c A) (Z : ℕ → ℕ → ℂ)
    (hZ : ∀ k l, Z k l = 0) : blk2 r c A Z = A := by
  funext k l
  simp only [blk2]
  split_ifs <;> first | rfl | (rw [hZ]; exact (hA _ _ (by omega)).symm) | exact (hA _ _ (by omega)).symm

theorem idV_add_eq_blk2 (a b : ℕ) : idV (a + b) = blk2 a a (idV a) (idV b) := by
  funext k l
  simp only [idV, blk2]
  split_ifs <;> first | rfl | omega | (exfalso; omega)

/-- **Block multiplication.** -/
theorem mmV_blk2 (r s t s' : ℕ) (A B C D : ℕ → ℕ → ℂ) :
    mmV (s + s') (blk2 r s A B) (blk2 s t C D) = blk2 r t (mmV s A C) (mmV s' B D) := by
  funext k l
  simp only [mmV, Finset.sum_range_add]
  have e1 : ∀ p ∈ range s, blk2 r s A B k p * blk2 s t C D p l =
      (if k < r then A k p else 0) * (if l < t then C p l else 0) := fun p hp => by
    have := Finset.mem_range.1 hp; simp [blk2, this]
  have e2 : ∀ x ∈ range s', blk2 r s A B k (s + x) * blk2 s t C D (s + x) l =
      (if k < r then 0 else B (k - r) x) * (if l < t then 0 else D x (l - t)) := fun x _ => by
    simp [blk2, show ¬ (s + x < s) by omega]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  simp only [blk2]
  by_cases hk : k < r <;> by_cases hl : l < t <;> simp [hk, hl, mmV]

theorem ctV_sigV (i j : ℕ) : ctV (sigV i j) = sigV j i := by
  funext k l
  simp only [ctV, sigV]
  by_cases hk : k < j + i
  · by_cases hl : l < j + i
    · have e : (l = flipN i j k) ↔ (k = flipN j i l) := by
        constructor
        · rintro rfl; exact (flipN_flipN (by omega)).symm
        · rintro rfl; exact (@flipN_flipN j i l hl).symm
      by_cases h : k = flipN j i l
      · rw [ite_eq_left ⟨by omega, by omega, e.2 h⟩, ite_eq_left ⟨hk, hl, h⟩, star_one]
      · rw [ite_eq_right (fun h' => h (e.1 h'.2.2)), ite_eq_right (fun h' => h h'.2.2), star_zero]
    · rw [ite_eq_right (fun h' => hl (by omega)), ite_eq_right (fun h' => hl h'.2.1), star_zero]
  · rw [ite_eq_right (fun h' => hk (by omega)), ite_eq_right (fun h' => hk h'.1), star_zero]

/-- **Rectangular naturality of the block transposition**: `σ_{r',r} (A ⊕ B) = (B ⊕ A) σ_{c',c}`. -/
theorem sigV_mmV_blk2 {r c r' c' : ℕ} {A B : ℕ → ℕ → ℂ} (hA : RS r c A) (hB : RS r' c' B) :
    mmV (r + r') (sigV r' r) (blk2 r c A B) = mmV (c' + c) (blk2 r' c' B A) (sigV c' c) := by
  funext k l
  simp only [mmV, sigV_eq_permV]
  rw [show r' + r = r + r' from Nat.add_comm _ _]
  rw [sum_permV_mul (g := flipN r r') (fun p hp => flipN_lt hp)
      (fun p hp => @flipN_flipN r r' p hp) (fun q hq => @flipN_flipN r' r q (by omega)),
    sum_mul_permV (fun q hq => flipN_lt hq)]
  simp only [blk2, flipN]
  split_ifs <;> first | rfl | omega | (exact hA _ _ (by omega)) | (exact hB _ _ (by omega)) |
    (exact (hA _ _ (by omega)).symm) | (exact (hB _ _ (by omega)).symm) | (congr 1 <;> omega)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
