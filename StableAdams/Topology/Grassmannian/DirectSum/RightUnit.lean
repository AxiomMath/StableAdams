module

public import StableAdams.Topology.Grassmannian.DirectSum.SingularCommutativity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The right-unit homotopy `P ⊕ 0 ≃ P` on `G∞(k)`

A path of isometries `U_t` of `ℂ^∞` from the identity to the even embedding `e_b ↦ e_{2b}`: during the time interval
`[1/(b+1), 1/b]` the coordinate `b ≥ 1` is rotated (really) onto `2b`, larger coordinates first; `e_0` is fixed.
Explicitly `U_t e_b = c_b(t) e_b + s_b(t) e_{2b}`, and the cross terms vanish because `s_b(t) ≠ 0` forces
`c_{2b}(t) = 0` (`dblS_mul_dblC_two`). On each stage `U_t` is a continuous family of `(N+N) × N` isometries
(`dblMat_isometry`), so conjugation is a homotopy on `G∞(k)` landing stage `N` in stage `N+N`.

* `dblTh b t`, `dblC`, `dblS`; `dblMat t N`, `dblMat_isometry : Uᴴ U = 1`;
* `dblGrass t P`: `U P Uᴴ` is again a rank-`k` projection (no square-matrix or unit hypothesis);
* `dblFun t A` (the padded formula) with `padG_dblGrass`;
* **`dblG t : G∞(k) → G∞(k)`**, continuous on `I × G∞(k)`, `dblG_zero` (identity) and `dblG_one`
  (`= P ⊕ 0`, the interleaved sum with the rank-zero point `zeroG`, after the rank relabelling `k + 0 = k`);
* **`unitRHomotopy k : ContinuousMap.Homotopy (id) (P ↦ P ⊕ 0)`**;
* **`unitCyl k`**: its simplicial cylinder on `Sing G∞(k)`, from `𝟙` to `Sing(P ↦ P ⊕ 0)`.
-/

noncomputable section

open Matrix Topology Function Real CategoryTheory MonoidalCategory Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The rotation schedule -/

/-- The rotation parameter of coordinate `b` at time `t`: `0` for `b = 0`, otherwise the clamped affine
parameter of the interval `[1/(b+1), 1/b]`. -/
def dblTh (b : ℕ) (t : ℝ) : ℝ :=
  if b = 0 then 0 else max 0 (min 1 ((t - 1 / (b + 1)) * (b * (b + 1))))

/-- `cos (π θ_b(t) / 2)`. -/
def dblC (b : ℕ) (t : ℝ) : ℂ := (Real.cos (π * dblTh b t / 2) : ℂ)

/-- `sin (π θ_b(t) / 2)`. -/
def dblS (b : ℕ) (t : ℝ) : ℂ := (Real.sin (π * dblTh b t / 2) : ℂ)

theorem dblTh_nonneg (b : ℕ) (t : ℝ) : 0 ≤ dblTh b t := by
  unfold dblTh; split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem continuous_dblTh (b : ℕ) : Continuous (dblTh b) := by
  unfold dblTh; split_ifs
  · exact continuous_const
  · exact continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).mul continuous_const))

theorem continuous_dblC (b : ℕ) : Continuous (dblC b) :=
  Complex.continuous_ofReal.comp (Real.continuous_cos.comp
    ((continuous_const.mul (continuous_dblTh b)).div_const _))

theorem continuous_dblS (b : ℕ) : Continuous (dblS b) :=
  Complex.continuous_ofReal.comp (Real.continuous_sin.comp
    ((continuous_const.mul (continuous_dblTh b)).div_const _))

theorem dblC_sq_add (b : ℕ) (t : ℝ) : dblC b t * dblC b t + dblS b t * dblS b t = 1 := by
  simp only [dblC, dblS]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  simp

theorem dblS_zero (t : ℝ) : dblS 0 t = 0 := by simp [dblS, dblTh]

theorem dblC_zero (t : ℝ) : dblC 0 t = 1 := by simp [dblC, dblTh]

/-- **The schedule**: once coordinate `b` has started to move, coordinate `2b` has finished. -/
theorem dblTh_two_eq_one {b : ℕ} (hb : b ≠ 0) {t : ℝ} (h : 0 < dblTh b t) : dblTh (2 * b) t = 1 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb
  simp only [dblTh, hb, ↓reduceIte] at h
  have hx : 0 < (t - 1 / (b + 1)) * (b * (b + 1)) := by
    by_contra hc; push_neg at hc
    have : min 1 ((t - 1 / (b + 1)) * (b * (b + 1))) ≤ 0 := (min_le_right _ _).trans hc
    exact absurd h (not_lt.2 (max_le le_rfl this))
  have hpos : (0 : ℝ) < b * (b + 1) := by positivity
  have ht : 1 / (b + 1) < t := by
    have := (pos_of_mul_pos_left hx hpos.le); linarith
  have h2b : (2 * b : ℕ) ≠ 0 := by omega
  simp only [dblTh, h2b, ↓reduceIte]
  push_cast
  have key : 1 ≤ (t - 1 / (2 * b + 1)) * (2 * b * (2 * b + 1)) := by
    have e : (t - 1 / (2 * (b : ℝ) + 1)) * (2 * b * (2 * b + 1)) = t * (2 * b * (2 * b + 1)) - 2 * b := by
      field_simp
    rw [e]
    have : 1 / ((b : ℝ) + 1) * (2 * b * (2 * b + 1)) ≥ 1 + 2 * b := by
      rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_lt_mul_of_pos_right ht (show (0 : ℝ) < 2 * b * (2 * b + 1) by positivity)]
  rw [min_eq_left key, max_eq_right zero_le_one]

theorem dblS_mul_dblC_two (b : ℕ) (t : ℝ) : dblS b t * dblC (2 * b) t = 0 := by
  by_cases hb : b = 0
  · subst hb; rw [dblS_zero, zero_mul]
  rcases (dblTh_nonneg b t).lt_or_eq with h | h
  · rw [dblC, dblTh_two_eq_one hb h]; simp
  · rw [dblS, ← h]; simp

theorem star_dblC (b : ℕ) (t : ℝ) : star (dblC b t) = dblC b t := Complex.conj_ofReal _
theorem star_dblS (b : ℕ) (t : ℝ) : star (dblS b t) = dblS b t := Complex.conj_ofReal _

/-! ### The finite isometries -/

/-- `U_t` on stage `N`: `U e_b = c_b e_b + s_b e_{2b}`, as an `(N+N) × N` matrix. -/
def dblMat (t : ℝ) (N : ℕ) : Matrix (Fin (N + N)) (Fin N) ℂ := fun i a =>
  (if i.1 = a.1 then dblC a.1 t else 0) + (if i.1 = 2 * a.1 then dblS a.1 t else 0)

theorem star_dblMat {N : ℕ} (t : ℝ) (i : Fin (N + N)) (a : Fin N) : star (dblMat t N i a) = dblMat t N i a := by
  unfold dblMat; rw [star_add]; congr 1 <;> split_ifs <;> simp [star_dblC, star_dblS]

theorem sum_val_eq {L : ℕ} (x : ℕ) (hx : x < L) (f : Fin L → ℂ) :
    ∑ i : Fin L, (if i.1 = x then f i else 0) = f ⟨x, hx⟩ := by
  rw [Finset.sum_eq_single ⟨x, hx⟩]
  · simp
  · intro i _ hi; rw [ite_eq_right]; exact fun h => hi (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem two_mul_lt {N : ℕ} (a : Fin N) : 2 * a.1 < N + N := by have := a.2; omega
theorem val_lt {N : ℕ} (a : Fin N) : a.1 < N + N := by have := a.2; omega

/-- Column expansion. -/
theorem sum_dblMat_mul {N : ℕ} (t : ℝ) (a : Fin N) (g : Fin (N + N) → ℂ) :
    ∑ i, dblMat t N i a * g i = dblC a.1 t * g ⟨a.1, val_lt a⟩ + dblS a.1 t * g ⟨2 * a.1, two_mul_lt a⟩ := by
  simp only [dblMat, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [sum_val_eq a.1 (val_lt a) (fun i => dblC a.1 t * g i), sum_val_eq (2 * a.1) (two_mul_lt a) (fun i => dblS a.1 t * g i)]

theorem dblMat_apply_val {N : ℕ} (t : ℝ) (a b : Fin N) :
    dblMat t N ⟨a.1, val_lt a⟩ b = (if a = b then dblC b.1 t else 0) + (if a.1 = 2 * b.1 then dblS b.1 t else 0) := by
  simp only [dblMat, Fin.ext_iff]

theorem dblMat_apply_two {N : ℕ} (t : ℝ) (a b : Fin N) :
    dblMat t N ⟨2 * a.1, two_mul_lt a⟩ b =
      (if 2 * a.1 = b.1 then dblC b.1 t else 0) + (if a = b then dblS b.1 t else 0) := by
  simp only [dblMat, Fin.ext_iff]
  congr 1
  by_cases h : a.1 = b.1
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- **`U_t` is an isometry**: `Uᴴ U = 1`. -/
theorem dblMat_isometry {N : ℕ} (t : ℝ) : (dblMat t N)ᴴ * dblMat t N = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  have e : ∀ i, (dblMat t N)ᴴ a i * dblMat t N i b = dblMat t N i a * dblMat t N i b := fun i => by
    rw [conjTranspose_apply, star_dblMat]
  simp only [e]
  rw [sum_dblMat_mul, dblMat_apply_val, dblMat_apply_two, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have h1 : a.1 ≠ 2 * a.1 ∨ a.1 = 0 := by omega
    rcases h1 with h1 | h1
    · rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right (Ne.symm h1), ite_eq_left rfl, ite_eq_left rfl]
      simpa using dblC_sq_add a.1 t
    · rw [h1]; simp [dblS_zero, dblC_zero]
  · rw [ite_eq_right hab, ite_eq_right hab, ite_eq_right hab]
    simp only [add_zero, zero_add, mul_ite, mul_zero]
    have hc1 : (if a.1 = 2 * b.1 then dblC a.1 t * dblS b.1 t else 0) = 0 := by
      split_ifs with h
      · rw [h, mul_comm]; exact dblS_mul_dblC_two b.1 t
      · rfl
    have hc2 : (if 2 * a.1 = b.1 then dblS a.1 t * dblC b.1 t else 0) = 0 := by
      split_ifs with h
      · rw [← h]; exact dblS_mul_dblC_two a.1 t
      · rfl
    rw [hc1, hc2, add_zero]

theorem continuous_dblMat (N : ℕ) : Continuous fun t : ℝ => dblMat t N := by
  refine continuous_pi fun i => continuous_pi fun a => ?_
  unfold dblMat
  refine Continuous.add ?_ ?_ <;> split_ifs
  · exact continuous_dblC _
  · exact continuous_const
  · exact continuous_dblS _
  · exact continuous_const

/-! ### Conjugation of stage projections -/

theorem dblGrass_mem {k N : ℕ} (t : ℝ) (P : Grass k N) :
    dblMat t N * P.1 * (dblMat t N)ᴴ ∈ Grass k (N + N) := by
  set U := dblMat t N
  have hu : Uᴴ * U = 1 := dblMat_isometry t
  have hP := P.2.1
  have hps : P.1ᴴ = P.1 := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  refine ⟨isStarProjection_iff'.mpr ⟨?_, ?_⟩, ?_⟩
  · change U * P.1 * Uᴴ * (U * P.1 * Uᴴ) = U * P.1 * Uᴴ
    calc U * P.1 * Uᴴ * (U * P.1 * Uᴴ) = U * P.1 * (Uᴴ * U) * P.1 * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P.1 * P.1) * Uᴴ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * P.1 * Uᴴ := by rw [hP.isIdempotentElem.eq]
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hps,
      Matrix.mul_assoc]
  · have hr : P.1.rank = k := P.2.2
    have hback : Uᴴ * (U * P.1 * Uᴴ) * U = P.1 := by
      calc Uᴴ * (U * P.1 * Uᴴ) * U = (Uᴴ * U) * P.1 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = P.1 := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    refine le_antisymm ?_ ?_
    · calc (U * P.1 * Uᴴ).rank ≤ P.1.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
        _ = k := hr
    · calc k = P.1.rank := hr.symm
        _ = (Uᴴ * (U * P.1 * Uᴴ) * U).rank := by rw [hback]
        _ ≤ (U * P.1 * Uᴴ).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Conjugation of a stage-`N` projection by `U_t`, landing in stage `N+N`. -/
def dblGrass {k N : ℕ} (t : ℝ) (P : Grass k N) : Grass k (N + N) := ⟨_, dblGrass_mem t P⟩

/-- The coefficient of the even-partner slot: `s_{i/2}` if `i` is even, else `0`. -/
def dblW (t : ℝ) (i : ℕ) : ℂ := if i % 2 = 0 then dblS (i / 2) t else 0

/-- **The padded formula** of conjugation by `U_t`. -/
def dblFun (t : ℝ) (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  dblC i t * (dblC j t * A i j + dblW t j * A i (j / 2)) +
    dblW t i * (dblC j t * A (i / 2) j + dblW t j * A (i / 2) (j / 2))

/-- Row expansion, padded. -/
theorem sum_row_dblMat {N : ℕ} (t : ℝ) (i : Fin (N + N)) (f : Fin N → ℂ) (fp : ℕ → ℂ)
    (hf : ∀ a : Fin N, fp a.1 = f a) (hz : ∀ a, N ≤ a → fp a = 0) :
    ∑ a, dblMat t N i a * f a = dblC i.1 t * fp i.1 + dblW t i.1 * fp (i.1 / 2) := by
  simp only [dblMat, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i.1 < N
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · rw [ite_eq_left rfl, ← hf]
      · intro a _ ha; rw [ite_eq_right]; intro h; exact ha (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hz _ (not_lt.1 hi), mul_zero]
      exact Finset.sum_eq_zero fun a _ => ite_eq_right (by have := a.2; omega)
  · by_cases he : i.1 % 2 = 0 ∧ i.1 / 2 < N
    · rw [Finset.sum_eq_single ⟨i.1 / 2, he.2⟩]
      · rw [ite_eq_left (by simp only; omega), dblW, ite_eq_left he.1, ← hf]
      · intro a _ ha; rw [ite_eq_right]; intro h; exact ha (Fin.ext (by simp only; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz' : dblW t i.1 * fp (i.1 / 2) = 0 := by
        rcases not_and_or.1 he with h | h
        · rw [dblW, ite_eq_right h, zero_mul]
        · rw [hz _ (not_lt.1 h), mul_zero]
      rw [hz']
      refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => he ⟨by omega, by have := a.2; omega⟩

theorem padG_dblGrass {k N : ℕ} (t : ℝ) (P : Grass k N) :
    padG k (N + N) (dblGrass t P) = dblFun t (padG k N P) := by
  funext i j
  have hz : ∀ (r : ℕ) (a : ℕ), N ≤ a → padG k N P a r = 0 := fun r a ha => by simp [padG, not_lt.2 ha]
  have hz' : ∀ (r : ℕ) (a : ℕ), N ≤ a → padG k N P r a = 0 := fun r a ha => by
    unfold padG; split_ifs <;> first | rfl | omega
  by_cases hi : i < N + N
  · by_cases hj : j < N + N
    · have hl : padG k (N + N) (dblGrass t P) i j =
          (dblMat t N * P.1 * (dblMat t N)ᴴ) ⟨i, hi⟩ ⟨j, hj⟩ := by
        simp only [padG, hi, hj, ↓reduceDIte]; rfl
      rw [hl, Matrix.mul_apply]
      have hcol : ∀ a : Fin N, (dblMat t N * P.1) ⟨i, hi⟩ a =
          dblC i t * padG k N P i a.1 + dblW t i * padG k N P (i / 2) a.1 := fun a => by
        rw [Matrix.mul_apply]
        exact sum_row_dblMat t ⟨i, hi⟩ (fun b => P.1 b a) (fun r => padG k N P r a.1)
          (fun b => by simp [padG, b.2, a.2]) (fun r hr => hz _ r hr)
      have e : ∀ a : Fin N, (dblMat t N * P.1) ⟨i, hi⟩ a * (dblMat t N)ᴴ a ⟨j, hj⟩ =
          dblMat t N ⟨j, hj⟩ a * (dblC i t * padG k N P i a.1 + dblW t i * padG k N P (i / 2) a.1) := fun a => by
        rw [hcol, conjTranspose_apply, mul_comm, star_dblMat]
      simp only [e]
      rw [sum_row_dblMat t ⟨j, hj⟩ _ (fun r => dblC i t * padG k N P i r + dblW t i * padG k N P (i / 2) r)
        (fun _ => rfl) (fun r hr => by rw [hz' _ r hr, hz' _ r hr]; ring)]
      simp only [dblFun]
      ring
    · have h1 : ∀ r, padG k N P r j = 0 := fun r => hz' r j (by omega)
      have h2 : ∀ r, padG k N P r (j / 2) = 0 := fun r => hz' r (j / 2) (by omega)
      simp only [padG, hi, hj, ↓reduceDIte, dblFun]
      simp only [padG] at h1 h2
      rw [h1, h1, h2, h2]; ring
  · have h1 : ∀ r, padG k N P i r = 0 := fun r => hz r i (by omega)
    have h2 : ∀ r, padG k N P (i / 2) r = 0 := fun r => hz r (i / 2) (by omega)
    simp only [padG, hi, ↓reduceDIte, dblFun]
    simp only [padG] at h1 h2
    rw [h1, h1, h2, h2]; ring

theorem continuous_dblGrass {k N : ℕ} : Continuous fun p : ℝ × Grass k N => dblGrass p.1 p.2 :=
  Continuous.subtype_mk ((((continuous_dblMat N).comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).matrix_mul
    ((continuous_dblMat N).comp continuous_fst).matrix_conjTranspose) _

/-! ### The homotopy on `G∞(k)` -/

/-- **Conjugation by `U_t` on `G∞(k)`.** -/
def dblG {k : ℕ} (t : ℝ) (P : Ginf k) : Ginf k :=
  ⟨dblFun t P.1, by
    obtain ⟨N, P', h⟩ := P.2
    exact ⟨N + N, dblGrass t P', by rw [padG_dblGrass, h]⟩⟩

theorem dblG_stg {k N : ℕ} (t : ℝ) (P : Grass k N) : dblG t (stgG k N P) = stgG k (N + N) (dblGrass t P) :=
  Subtype.ext (padG_dblGrass t P).symm

theorem dblTh_at_zero (b : ℕ) : dblTh b 0 = 0 := by
  unfold dblTh; split_ifs with hb
  · rfl
  · have : (0 - 1 / ((b : ℝ) + 1)) * (b * (b + 1)) ≤ 0 := by
      have : (0 : ℝ) ≤ 1 / ((b : ℝ) + 1) * (b * (b + 1)) := by positivity
      linarith [show (0 - 1 / ((b : ℝ) + 1)) * (b * (b + 1)) = -(1 / ((b : ℝ) + 1) * (b * (b + 1))) by ring]
    exact max_eq_left ((min_le_right _ _).trans this)

theorem dblTh_at_one {b : ℕ} (hb : b ≠ 0) : dblTh b 1 = 1 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb
  simp only [dblTh, hb, ↓reduceIte]
  have : 1 ≤ (1 - 1 / ((b : ℝ) + 1)) * (b * (b + 1)) := by
    have e : (1 - 1 / ((b : ℝ) + 1)) * (b * (b + 1)) = b * b := by field_simp; ring
    rw [e]; nlinarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem dblG_zero {k : ℕ} (P : Ginf k) : dblG 0 P = P := by
  apply Subtype.ext; funext i j
  have hc : ∀ b, dblC b 0 = 1 := fun b => by simp [dblC, dblTh_at_zero]
  have hw : ∀ b, dblW 0 b = 0 := fun b => by
    unfold dblW; split_ifs
    · simp [dblS, dblTh_at_zero]
    · rfl
  change dblFun 0 P.1 i j = P.1 i j
  simp only [dblFun, hc, hw]; ring

/-- The rank-zero point of `G∞(0)`: the zero projection. -/
def zeroG : Ginf 0 :=
  ⟨fun _ _ => 0, ⟨0, ⟨0, ⟨IsStarProjection.zero _, Matrix.rank_zero⟩⟩, by funext i j; simp [padG]⟩⟩

theorem zeroG_val : zeroG.1 = fun _ _ => 0 := rfl

theorem dblFun_one (A : ℕ → ℕ → ℂ) (i j : ℕ) : dblFun 1 A i j = ilGfun A (fun _ _ => 0) i j := by
  have hc : ∀ b, dblC b 1 = if b = 0 then 1 else 0 := fun b => by
    split_ifs with hb
    · subst hb; exact dblC_zero 1
    · simp [dblC, dblTh_at_one hb]
  have hw : ∀ b, dblW 1 b = if b % 2 = 0 ∧ b ≠ 0 then 1 else 0 := fun b => by
    unfold dblW
    by_cases h2 : b % 2 = 0
    · by_cases h0 : b = 0
      · subst h0; simp [dblS_zero]
      · rw [ite_eq_left h2, ite_eq_left ⟨h2, h0⟩]; simp [dblS, dblTh_at_one (show b / 2 ≠ 0 by omega)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.1)]
  simp only [dblFun, hc, hw, ilGfun]
  rcases Nat.eq_zero_or_pos i with hi | hi <;> rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hi; subst hj; simp
  · subst hi
    by_cases h2 : j % 2 = 0
    · simp [h2, show j ≠ 0 by omega]
    · simp [h2, show j ≠ 0 by omega]
  · subst hj
    by_cases h2 : i % 2 = 0
    · simp [h2, show i ≠ 0 by omega]
    · simp [h2, show i ≠ 0 by omega]
  · by_cases h2 : i % 2 = 0 <;> by_cases h3 : j % 2 = 0 <;> simp [h2, h3, show i ≠ 0 by omega, show j ≠ 0 by omega]

/-- **At time one, conjugation by `U_1` is the interleaved sum with the rank-zero point.** -/
theorem dblG_one {k : ℕ} (P : Ginf k) : dblG 1 P = reGfun (Nat.add_zero k) (sumGinf P zeroG) :=
  Subtype.ext (funext fun i => funext fun j => dblFun_one P.1 i j)

theorem continuous_dblG {k : ℕ} : Continuous fun p : unitInterval × Ginf k => dblG (p.1 : ℝ) p.2 :=
  Union.continuous_of_stg_prod _ fun N => by
    have : (fun p : unitInterval × Grass k N => dblG (p.1 : ℝ) (stgG k N p.2)) =
        stgG k (N + N) ∘ (fun p : ℝ × Grass k N => dblGrass p.1 p.2) ∘
          fun p : unitInterval × Grass k N => ((p.1 : ℝ), p.2) :=
      funext fun p => dblG_stg _ _
    rw [this]
    exact (Union.continuous_stg _ _).comp (continuous_dblGrass.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

/-- **The right-unit map** `P ↦ P ⊕ 0` on `G∞(k)` (after the rank relabelling `k + 0 = k`). -/
def unitR (k : ℕ) : C(Ginf k, Ginf k) :=
  ⟨fun P => reGfun (Nat.add_zero k) (sumGinf P zeroG),
    ((continuous_dblG (k := k)).comp (f := fun P : Ginf k => ((1 : unitInterval), P))
      ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).congr fun P => by
        show dblG ((1 : unitInterval) : ℝ) P = _
        rw [Set.Icc.coe_one, dblG_one]⟩

theorem unitR_apply {k : ℕ} (P : Ginf k) : unitR k P = reGfun (Nat.add_zero k) (sumGinf P zeroG) := rfl

/-- **The right-unit homotopy** `id ≃ (P ↦ P ⊕ 0)` on `G∞(k)`. -/
def unitRHomotopy (k : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (Ginf k)) (unitR k) where
  toFun p := dblG (p.1 : ℝ) p.2
  continuous_toFun := continuous_dblG
  map_zero_left P := by
    show dblG ((0 : unitInterval) : ℝ) P = P
    rw [Set.Icc.coe_zero]; exact dblG_zero P
  map_one_left P := by
    show dblG ((1 : unitInterval) : ℝ) P = _
    rw [Set.Icc.coe_one]; exact dblG_one P

end StableAdams.ConnectiveComplexKTheory.KGeom
