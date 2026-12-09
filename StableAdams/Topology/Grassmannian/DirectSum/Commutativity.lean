module

public import StableAdams.Topology.VectorBundle.Tautological.InfiniteDirectSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The commutativity homotopy of the interleaved sums on `G∞(k)`

The coordinate pairs `(2a, 2a+1)` of `ℂ^∞` are rotated simultaneously by `[[cos θ, i sin θ], [i sin θ, cos θ]]`,
`θ = π t / 2`. This is a path of unitaries on every even ambient stage, compatible with zero-padding, from `1` to
`i·swap`; conjugation by it is a homotopy on `G∞(k)` from the identity to conjugation by the coordinate swap
`swapIdx` (`2a ↔ 2a+1`).

* `kap t i a`, `rotFun t A` (the padded conjugation formula), `rotMat t L`: the finite rotation unitary
  (`rotMat_mul_conjTranspose`);
* `rotGrass t P`: conjugation of a stage-`(N+N)` projection, again a rank-`k` projection;
* **`rotG t : G∞(k) → G∞(k)`**, stagewise (`padG_rotGrass`), with **`rotG_zero`** (identity) and **`swapG_apply`**
  (`swapG k = rotG 1` and `(swapG k P) i j = P (swapIdx i) (swapIdx j)`);
* **`rotHomotopy k : ContinuousMap.Homotopy id (swapG k)`**, continuous on `I × G∞(k)`;
* **`sumGinf_comm`**: `(Q ⊕ P) = swapG (P ⊕ Q)` on underlying functions, so `P ⊕ Q` and `Q ⊕ P` are joined by
  `rotHomotopy`.
-/

noncomputable section

open Matrix Topology Function Real

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The rotation coefficients -/

/-- `cos (π t / 2)`. -/
def cR (t : ℝ) : ℂ := (Real.cos (π * t / 2) : ℂ)

/-- `i sin (π t / 2)`. -/
def sR (t : ℝ) : ℂ := Complex.I * (Real.sin (π * t / 2) : ℂ)

/-- The coefficient of the rotated coordinate `2⌊i/2⌋ + a` in the image of `e_i`. -/
def kap (t : ℝ) (i a : ℕ) : ℂ := if i % 2 = a then cR t else sR t

theorem star_cR (t : ℝ) : star (cR t) = cR t := Complex.conj_ofReal _

theorem star_sR (t : ℝ) : star (sR t) = -sR t := by
  show (starRingEnd ℂ) (Complex.I * _) = _
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, sR]; ring

theorem cR_mul_cR_add (t : ℝ) : cR t * star (cR t) + sR t * star (sR t) = 1 := by
  rw [star_cR, star_sR]
  simp only [cR, sR]
  have h := Real.cos_sq_add_sin_sq (π * t / 2)
  have : ((Real.cos (π * t / 2) : ℂ)) * (Real.cos (π * t / 2) : ℂ) +
      Complex.I * (Real.sin (π * t / 2) : ℂ) * -(Complex.I * (Real.sin (π * t / 2) : ℂ)) =
      ((Real.cos (π * t / 2) ^ 2 + Real.sin (π * t / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [this, h]; simp

theorem cross_zero (t : ℝ) : cR t * star (sR t) + sR t * star (cR t) = 0 := by
  rw [star_cR, star_sR]; ring

theorem continuous_cR : Continuous cR :=
  Complex.continuous_ofReal.comp (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _))

theorem continuous_sR : Continuous sR :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)))

theorem continuous_kap (i a : ℕ) : Continuous fun t => kap t i a := by
  unfold kap; split_ifs
  · exact continuous_cR
  · exact continuous_sR

/-! ### The padded formula -/

/-- Conjugation by the pair rotation, on padded functions. -/
def rotFun (t : ℝ) (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  (kap t i 0 * A (2 * (i / 2)) (2 * (j / 2)) * star (kap t j 0) +
      kap t i 0 * A (2 * (i / 2)) (2 * (j / 2) + 1) * star (kap t j 1)) +
    (kap t i 1 * A (2 * (i / 2) + 1) (2 * (j / 2)) * star (kap t j 0) +
      kap t i 1 * A (2 * (i / 2) + 1) (2 * (j / 2) + 1) * star (kap t j 1))

theorem rotFun_zero (A : ℕ → ℕ → ℂ) : rotFun 0 A = A := by
  funext i j
  have c0 : cR 0 = 1 := by simp [cR]
  have s0 : sR 0 = 0 := by simp [sR]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    simp only [rotFun, kap, hi, hj, c0, s0, star_one, star_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] <;>
    congr 1 <;> omega

theorem rotFun_one (A : ℕ → ℕ → ℂ) (i j : ℕ) : rotFun 1 A i j = A (swapIdx i) (swapIdx j) := by
  have c1 : cR 1 = 0 := by simp [cR, Real.cos_pi_div_two]
  have s1 : sR 1 = Complex.I := by simp [sR, Real.sin_pi_div_two]
  have hII : Complex.I * star Complex.I = 1 := by simp [Complex.conj_I]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    simp only [rotFun, kap, hi, hj, c1, s1, star_zero, mul_zero, zero_mul, add_zero, zero_add,
      show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, swapIdx] <;>
    · rw [mul_comm Complex.I, mul_assoc, hII, mul_one]
      congr 1 <;> omega

/-! ### The finite rotation unitary -/

/-- The pair rotation on `ℂ^L`. -/
def rotMat (t : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℂ := fun i p => if i.1 / 2 = p.1 / 2 then kap t i.1 (p.1 % 2) else 0

theorem pair_lt {N : ℕ} (i : Fin (N + N)) : 2 * (i.1 / 2) + 1 < N + N := by have := i.2; omega

/-- The even partner `2⌊i/2⌋`. -/
def pe {N : ℕ} (i : Fin (N + N)) : Fin (N + N) := ⟨2 * (i.1 / 2), by have := pair_lt i; omega⟩

/-- The odd partner `2⌊i/2⌋ + 1`. -/
def po {N : ℕ} (i : Fin (N + N)) : Fin (N + N) := ⟨2 * (i.1 / 2) + 1, pair_lt i⟩

theorem pe_ne_po {N : ℕ} (i : Fin (N + N)) : pe i ≠ po i := fun h => by
  have := congrArg Fin.val h; simp [pe, po] at this

theorem sum_pair {N : ℕ} (i : Fin (N + N)) (f : Fin (N + N) → ℂ) (hf : ∀ p : Fin (N + N), p.1 / 2 ≠ i.1 / 2 → f p = 0) :
    ∑ p, f p = f (pe i) + f (po i) := by
  refine Fintype.sum_eq_add _ _ (pe_ne_po i) fun p hp => hf p fun h => ?_
  rcases Nat.mod_two_eq_zero_or_one p.1 with h2 | h2
  · exact hp.1 (Fin.ext (by simp [pe]; omega))
  · exact hp.2 (Fin.ext (by simp [po]; omega))

theorem rotMat_pe {N : ℕ} (t : ℝ) (i : Fin (N + N)) : rotMat t (N + N) i (pe i) = kap t i.1 0 := by
  simp [rotMat, pe]

theorem rotMat_po {N : ℕ} (t : ℝ) (i : Fin (N + N)) : rotMat t (N + N) i (po i) = kap t i.1 1 := by
  have h1 : (po i).1 / 2 = i.1 / 2 := by simp only [po]; omega
  have h2 : (po i).1 % 2 = 1 := by simp only [po]; omega
  unfold rotMat; rw [ite_eq_left h1.symm, h2]

theorem rotMat_off {N : ℕ} (t : ℝ) (i p : Fin (N + N)) (h : p.1 / 2 ≠ i.1 / 2) : rotMat t (N + N) i p = 0 := by
  simp only [rotMat]; rw [ite_eq_right (Ne.symm h)]

theorem pe_eq {N : ℕ} {i j : Fin (N + N)} (h : i.1 / 2 = j.1 / 2) : pe i = pe j := Fin.ext (by simp [pe, h])
theorem po_eq {N : ℕ} {i j : Fin (N + N)} (h : i.1 / 2 = j.1 / 2) : po i = po j := Fin.ext (by simp [po, h])

/-- **The pair rotation is unitary.** -/
theorem rotMat_mul_conjTranspose {N : ℕ} (t : ℝ) : rotMat t (N + N) * (rotMat t (N + N))ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_pair i _ (fun p hp => by rw [rotMat_off t i p hp, zero_mul]), conjTranspose_apply,
    conjTranspose_apply, rotMat_pe, rotMat_po, Matrix.one_apply]
  by_cases hij : i.1 / 2 = j.1 / 2
  · rw [pe_eq hij, po_eq hij, rotMat_pe, rotMat_po]
    by_cases he : i = j
    · subst he
      rw [ite_eq_left rfl]
      rcases Nat.mod_two_eq_zero_or_one i.1 with h | h <;> simp only [kap, h, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega,
        show (1 : ℕ) ≠ 0 by omega]
      · exact cR_mul_cR_add t
      · rw [add_comm]; exact cR_mul_cR_add t
    · rw [ite_eq_right he]
      have hne : i.1 % 2 ≠ j.1 % 2 := fun h => he (Fin.ext (by omega))
      rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
      · have h' : j.1 % 2 = 1 := by omega
        simp only [kap, h, h', ↓reduceIte, show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega]
        exact cross_zero t
      · have h' : j.1 % 2 = 0 := by omega
        simp only [kap, h, h', ↓reduceIte, show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega]
        rw [add_comm]; exact cross_zero t
  · rw [rotMat_off t j (pe i) (by simp [pe]; omega), rotMat_off t j (po i) (by simp [po]; omega),
      ite_eq_right (fun h => hij (by rw [h])), star_zero, mul_zero, mul_zero, add_zero]

theorem conjTranspose_mul_rotMat {N : ℕ} (t : ℝ) : (rotMat t (N + N))ᴴ * rotMat t (N + N) = 1 :=
  mul_eq_one_comm.1 (rotMat_mul_conjTranspose t)

theorem continuous_rotMat (L : ℕ) : Continuous fun t : ℝ => rotMat t L := by
  refine continuous_pi fun i => continuous_pi fun p => ?_
  unfold rotMat; split_ifs
  · exact continuous_kap _ _
  · exact continuous_const

/-! ### Conjugation of stage projections -/

theorem rotGrass_mem {k N : ℕ} (t : ℝ) (P : Grass k (N + N)) :
    rotMat t (N + N) * P.1 * (rotMat t (N + N))ᴴ ∈ Grass k (N + N) := by
  set R := rotMat t (N + N)
  have hu : Rᴴ * R = 1 := conjTranspose_mul_rotMat t
  have hP := P.2.1
  have hps : P.1ᴴ = P.1 := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  refine ⟨isStarProjection_iff'.mpr ⟨?_, ?_⟩, ?_⟩
  · change R * P.1 * Rᴴ * (R * P.1 * Rᴴ) = R * P.1 * Rᴴ
    calc R * P.1 * Rᴴ * (R * P.1 * Rᴴ) = R * P.1 * (Rᴴ * R) * P.1 * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = R * (P.1 * P.1) * Rᴴ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * P.1 * Rᴴ := by rw [hP.isIdempotentElem.eq]
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hps,
      Matrix.mul_assoc]
  · have hdR : IsUnit R.det := isUnit_det_of_right_inverse (rotMat_mul_conjTranspose t)
    have hdR' : IsUnit Rᴴ.det := isUnit_det_of_left_inverse (rotMat_mul_conjTranspose t)
    rw [rank_mul_eq_left_of_isUnit_det _ _ hdR', rank_mul_eq_right_of_isUnit_det _ _ hdR, P.2.2]

/-- Conjugation of a stage projection by the pair rotation. -/
def rotGrass {k N : ℕ} (t : ℝ) (P : Grass k (N + N)) : Grass k (N + N) := ⟨_, rotGrass_mem t P⟩

theorem padG_rotGrass {k N : ℕ} (t : ℝ) (P : Grass k (N + N)) :
    padG k (N + N) (rotGrass t P) = rotFun t (padG k (N + N) P) := by
  funext i j
  by_cases hi : i < N + N
  · by_cases hj : j < N + N
    · have hl : padG k (N + N) (rotGrass t P) i j =
          (rotMat t (N + N) * P.1 * (rotMat t (N + N))ᴴ) ⟨i, hi⟩ ⟨j, hj⟩ := by
        simp only [padG, hi, hj, ↓reduceDIte]; rfl
      rw [hl, Matrix.mul_apply, sum_pair ⟨j, hj⟩ _ (fun q hq => by rw [conjTranspose_apply, rotMat_off t _ q hq,
        star_zero, mul_zero]), Matrix.mul_apply, Matrix.mul_apply,
        sum_pair ⟨i, hi⟩ _ (fun p hp => by rw [rotMat_off t _ p hp, zero_mul]),
        sum_pair ⟨i, hi⟩ _ (fun p hp => by rw [rotMat_off t _ p hp, zero_mul]),
        conjTranspose_apply, conjTranspose_apply, rotMat_pe, rotMat_po, rotMat_pe, rotMat_po]
      have e1 : ∀ (a b : Fin (N + N)), P.1 a b = padG k (N + N) P a.1 b.1 := fun a b => by
        simp [padG, a.2, b.2]
      simp only [rotFun, e1, pe, po]
      ring
    · have hj' : ¬ 2 * (j / 2) < N + N := by omega
      have hj'' : ¬ 2 * (j / 2) + 1 < N + N := by omega
      simp [padG, hi, hj, rotFun, hj', hj'']
  · have hi' : ¬ 2 * (i / 2) < N + N := by omega
    have hi'' : ¬ 2 * (i / 2) + 1 < N + N := by omega
    simp [padG, hi, rotFun, hi', hi'']

theorem continuous_rotGrass {k N : ℕ} : Continuous fun p : ℝ × Grass k (N + N) => rotGrass p.1 p.2 :=
  Continuous.subtype_mk ((((continuous_rotMat (N + N)).comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).matrix_mul
    ((continuous_rotMat (N + N)).comp continuous_fst).matrix_conjTranspose) _

/-! ### The homotopy on `G∞(k)` -/

/-- **The pair rotation on `G∞(k)`** at time `t`. -/
def rotG {k : ℕ} (t : ℝ) (P : Ginf k) : Ginf k :=
  ⟨rotFun t P.1, by
    obtain ⟨N, P', h⟩ := P.2
    refine ⟨N + N, rotGrass t (Union.aIt (fun N => (aG : Grass k N → Grass k (N + 1))) N N P'), ?_⟩
    rw [padG_rotGrass]
    congr 1
    rw [← h]
    exact Union.pad_aIt (X := fun N => ↥(Grass k N)) (fun N => (aG : Grass k N → Grass k (N + 1)))
      (fun N P => padG_aG P) N N P'⟩

theorem rotG_stg {k N : ℕ} (t : ℝ) (P : Grass k N) :
    rotG t (stgG k N P) = stgG k (N + N) (rotGrass t (Union.aIt (fun N => (aG : Grass k N → Grass k (N + 1))) N N P)) := by
  apply Subtype.ext
  change rotFun t (padG k N P) = padG k (N + N) _
  rw [padG_rotGrass]
  congr 1
  exact (Union.pad_aIt (X := fun N => ↥(Grass k N)) (fun N => (aG : Grass k N → Grass k (N + 1)))
    (fun N P => padG_aG P) N N P).symm

theorem rotG_zero {k : ℕ} (P : Ginf k) : rotG 0 P = P := Subtype.ext (rotFun_zero P.1)

/-- **The swap conjugation** `swapG = rotG 1`. -/
abbrev swapG (k : ℕ) (P : Ginf k) : Ginf k := rotG 1 P

theorem swapG_apply {k : ℕ} (P : Ginf k) (i j : ℕ) : (swapG k P).1 i j = P.1 (swapIdx i) (swapIdx j) :=
  rotFun_one P.1 i j

theorem continuous_rotG {k : ℕ} : Continuous fun p : unitInterval × Ginf k => rotG (p.1 : ℝ) p.2 :=
  Union.continuous_of_stg_prod _ fun N => by
    have : (fun p : unitInterval × Grass k N => rotG (p.1 : ℝ) (stgG k N p.2)) =
        stgG k (N + N) ∘ (fun p : ℝ × Grass k (N + N) => rotGrass p.1 p.2) ∘
          fun p : unitInterval × Grass k N => ((p.1 : ℝ), Union.aIt (fun N => (aG : Grass k N → Grass k (N + 1))) N N p.2) :=
      funext fun p => rotG_stg _ _
    rw [this]
    exact (Union.continuous_stg _ _).comp (continuous_rotGrass.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_aItG N N).comp continuous_snd)))

/-- The swap conjugation as a continuous map. -/
def swapGC (k : ℕ) : C(Ginf k, Ginf k) :=
  ⟨swapG k, ((continuous_rotG (k := k)).comp (f := fun P : Ginf k => ((1 : unitInterval), P))
    ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).congr fun P => by
      show rotG ((1 : unitInterval) : ℝ) P = rotG 1 P
      rw [Set.Icc.coe_one]⟩

/-- **The commutativity homotopy**: `id ≃ swapG` on `G∞(k)`. -/
def rotHomotopy (k : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (Ginf k)) (swapGC k) where
  toFun p := rotG (p.1 : ℝ) p.2
  continuous_toFun := continuous_rotG
  map_zero_left P := by
    show rotG ((0 : unitInterval) : ℝ) P = P
    rw [Set.Icc.coe_zero]; exact rotG_zero P
  map_one_left P := by
    show rotG ((1 : unitInterval) : ℝ) P = rotG 1 P
    rw [Set.Icc.coe_one]

/-- **Commutativity of the interleaved sum up to the swap**: `Q ⊕ P = swapG (P ⊕ Q)` on underlying functions. -/
theorem sumGinf_comm {n m : ℕ} (P : Ginf n) (Q : Ginf m) :
    (sumGinf Q P).1 = (swapG (n + m) (sumGinf P Q)).1 := by
  funext i j
  rw [swapG_apply]
  exact ilGfun_comm P.1 Q.1 i j

end StableAdams.ConnectiveComplexKTheory.KGeom
