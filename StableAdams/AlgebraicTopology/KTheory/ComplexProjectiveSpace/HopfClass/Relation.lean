module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.GrassmannianPath
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.AntisymmetricLine
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.InjectiveReindex
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Hopf relation `[H] + [H] = [H] ⊗ [H] + [ℂ]` over `ℂP¹`

* `ppF P`, `wv`, `vs s`: on padded coordinates, `P ⊗ P` at the stage `4`, the antisymmetric unit vector
  `w = (e₁ - e₂)/√2` and the rotation `v_s = cos(πs/2) w + sin(πs/2) e₄`;
* `gM s P = P ⊗ P + v_s v_sᴴ` (stage `5`), **`gM_mem`**: a rank-two projection (`P ⊗ P` kills `v_s`, the
  `2 × 2` minors of a rank-one projection vanish); `continuous_gGr`;
* `hopfMap_one_eq`: the `t = 1` end of the Hopf path (`P ⊗ P + A`) is the `s = 0` end of the rotation;
* `rotσ` and **`rotMap_one_homotopic`**: the `s = 1` end `P ⊗ P + e₄ e₄ᴴ` is a coordinate reindexing of
  `H ⊗ H ⊕ ℂ` (`homotopic_of_inj`);
* **`hopf_relation`**: in the semiring `VectS (G(1,2))`, `[H] + [H] = [H] * [H] + 1`.
-/

noncomputable section

open Matrix Topology Function StableAdams.ConnectiveComplexKTheory.KGeom
open scoped Kronecker unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf

/-- `1/√2`. -/
def rr : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem rr_sq : rr * rr = 1 / 2 := by
  unfold rr
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem star_rr : star rr = rr := Complex.conj_ofReal _

theorem conj_rr : (starRingEnd ℂ) rr = rr := Complex.conj_ofReal _

/-- `P ⊗ P` on padded coordinates `2a + b`, stage `4`. -/
def ppF (P : Matrix (Fin 2) (Fin 2) ℂ) (i j : ℕ) : ℂ :=
  if h : i < 4 ∧ j < 4 then P ⟨i / 2, by omega⟩ ⟨j / 2, by omega⟩ * P ⟨i % 2, by omega⟩ ⟨j % 2, by omega⟩ else 0

/-- The antisymmetric unit vector `w = (e₁ - e₂)/√2`. -/
def wv (i : ℕ) : ℂ := if i = 1 then rr else if i = 2 then -rr else 0

/-- `cos (π s / 2)` and `sin (π s / 2)`. -/
def cS (s : ℝ) : ℂ := (Real.cos (Real.pi * s / 2) : ℝ)
def sS (s : ℝ) : ℂ := (Real.sin (Real.pi * s / 2) : ℝ)

/-- The rotated vector `v_s = cos w + sin e₄`. -/
def vs (s : ℝ) (i : ℕ) : ℂ := cS s * wv i + sS s * if i = 4 then 1 else 0

/-- The stage-five matrix `P ⊗ P + v_s v_sᴴ`. -/
def gF (s : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) (i j : ℕ) : ℂ := ppF P i j + vs s i * star (vs s j)

def gM (s : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 5) (Fin 5) ℂ := fun i j => gF s P i j

/-! ### Algebra -/

variable {P : Matrix (Fin 2) (Fin 2) ℂ}

theorem sum_five (f : Fin 5 → ℂ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_five]

theorem pp_v (hd : P 0 0 * P 1 1 = P 0 1 * P 1 0) (s : ℝ) (i : ℕ) :
    ∑ k : Fin 5, ppF P i k * vs s k = 0 := by
  rw [sum_five]
  unfold ppF vs wv
  by_cases hi : i < 4
  · simp only [hi, true_and]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num <;>
      first | ring1 | (linear_combination (cS s * rr) * hd) | (linear_combination (-(cS s * rr)) * hd) | (linear_combination (2 * cS s * rr) * hd) | (linear_combination (-(2 * cS s * rr)) * hd)
  · simp [hi]

theorem v_pp (hd : P 0 0 * P 1 1 = P 0 1 * P 1 0) (s : ℝ) (j : ℕ) :
    ∑ k : Fin 5, star (vs s k) * ppF P k j = 0 := by
  rw [sum_five]
  unfold ppF vs wv
  have hc : star (cS s) = cS s := Complex.conj_ofReal _
  have hs : star (sS s) = sS s := Complex.conj_ofReal _
  by_cases hj : j < 4
  · simp only [hj, and_true]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num [star_rr, hc, hs] <;>
      first | ring1 | (linear_combination (cS s * rr) * hd) | (linear_combination (-(cS s * rr)) * hd) | (linear_combination (2 * cS s * rr) * hd) | (linear_combination (-(2 * cS s * rr)) * hd)
  · simp [hj]

theorem v_norm (s : ℝ) : ∑ k : Fin 5, star (vs s k) * vs s k = 1 := by
  rw [sum_five]
  have hc : star (cS s) = cS s := Complex.conj_ofReal _
  have hs : star (sS s) = sS s := Complex.conj_ofReal _
  have h1 : cS s * cS s + sS s * sS s = 1 := by
    have h0 := Real.cos_sq_add_sin_sq (Real.pi * s / 2)
    unfold cS sS
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, h0]
    simp
  simp only [vs, wv]
  norm_num [star_rr, hc, hs]
  linear_combination (2 * cS s * cS s) * rr_sq + h1

theorem pp_pp (hP : P * P = P) (i j : ℕ) : ∑ k : Fin 5, ppF P i k * ppF P k j = ppF P i j := by
  rw [sum_five]
  have hPe : ∀ a b : Fin 2, P a b = P a 0 * P 0 b + P a 1 * P 1 b := fun a b => by
    have := congrFun (congrFun hP a) b
    rw [Matrix.mul_apply, Fin.sum_univ_two] at this; exact this.symm
  unfold ppF
  by_cases hi : i < 4 <;> by_cases hj : j < 4
  · simp only [hi, hj, true_and, and_true]
    norm_num
    rw [hPe ⟨i / 2, by omega⟩ ⟨j / 2, by omega⟩, hPe ⟨i % 2, by omega⟩ ⟨j % 2, by omega⟩]
    ring
  · simp [hj]
  · simp [hi]
  · simp [hi]

/-- **The stage-five matrices are rank-two projections.** -/
theorem gM_mem (s : ℝ) (P : Grass 1 2) : gM s P.1 ∈ Grass 2 5 := by
  have hP : P.1 * P.1 = P.1 := P.2.1.isIdempotentElem.eq
  have hd := det_zero_of_proj hP (trace_grass12 P)
  have hH := herm_grass P
  have hidem : gM s P.1 * gM s P.1 = gM s P.1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [gM, gF, add_mul, mul_add, Finset.sum_add_distrib]
    rw [pp_pp hP]
    have e2 : ∑ k : Fin 5, ppF P.1 i k * (vs s k * star (vs s j)) = 0 := by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, pp_v hd, zero_mul]
    have e3 : ∑ k : Fin 5, vs s i * star (vs s k) * ppF P.1 k j = 0 := by
      simp_rw [mul_assoc]; rw [← Finset.mul_sum, v_pp hd, mul_zero]
    have e4' : ∑ k : Fin 5, vs s i * star (vs s k) * (vs s k * star (vs s j)) = vs s i * star (vs s j) := by
      have : ∀ k : Fin 5, vs s i * star (vs s k) * (vs s k * star (vs s j)) =
          vs s i * (star (vs s k) * vs s k) * star (vs s j) := fun k => by ring
      simp_rw [this]; rw [← Finset.sum_mul, ← Finset.mul_sum, v_norm, mul_one]
    rw [e2, e3, e4']; ring
  have hherm : (gM s P.1)ᴴ = gM s P.1 := by
    ext i j
    simp only [conjTranspose_apply, gM, gF, star_add, star_mul', star_star]
    congr 1
    · unfold ppF
      by_cases hij : (j : ℕ) < 4 ∧ (i : ℕ) < 4
      · rw [dite_eq_left hij, dite_eq_left ⟨hij.2, hij.1⟩, star_mul']
        have h1 := congrFun (congrFun hH ⟨i / 2, by omega⟩) ⟨j / 2, by omega⟩
        have h2 := congrFun (congrFun hH ⟨i % 2, by omega⟩) ⟨j % 2, by omega⟩
        rw [conjTranspose_apply] at h1 h2
        rw [h1, h2]
      · rw [dite_eq_right hij, dite_eq_right (fun h => hij ⟨h.2, h.1⟩), star_zero]
    · ring
  refine ⟨isStarProjection_iff'.mpr ⟨hidem, by rw [star_eq_conjTranspose]; exact hherm⟩, ?_⟩
  have h := rank_eq_trace hidem
  have ht : trace (gM s P.1) = 2 := by
    have htr := trace_grass12 P
    rw [trace, Fin.sum_univ_two] at htr
    simp only [diag] at htr
    have hpp : ∑ k : Fin 5, ppF P.1 k k = 1 := by
      rw [sum_five]; simp only [ppF]; norm_num
      linear_combination (P.1 0 0 + P.1 1 1 + 1) * htr
    have e : trace (gM s P.1) = ∑ k : Fin 5, ppF P.1 k k + ∑ k : Fin 5, star (vs s k) * vs s k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [diag, gM, gF]; ring
    rw [e, hpp, v_norm]; norm_num
  rw [ht] at h
  exact_mod_cast h

/-- The rotation, as stage-five projections. -/
def gGr (s : ℝ) (P : Grass 1 2) : Grass 2 5 := ⟨gM s P.1, gM_mem s P⟩

theorem continuous_gGr : Continuous fun p : ℝ × Grass 1 2 => gGr p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous cS := Complex.continuous_ofReal.comp (Real.continuous_cos.comp (by fun_prop))
  have hs : Continuous sS := Complex.continuous_ofReal.comp (Real.continuous_sin.comp (by fun_prop))
  have hv : ∀ i : ℕ, Continuous fun s : ℝ => vs s i := fun i =>
    (hc.mul continuous_const).add (hs.mul continuous_const)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun p : ℝ × Grass 1 2 => ppF p.2.1 i j + vs p.1 i * star (vs p.1 j)
  refine Continuous.add ?_ (((hv i).comp continuous_fst).mul (((hv j).comp continuous_fst).star))
  unfold ppF
  split_ifs
  · exact (((continuous_subtype_val.comp continuous_snd).matrix_elem _ _).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_elem _ _))
  · exact continuous_const

/-- The rotation maps. -/
def rotMap (s : I) : C(Grass 1 2, MS) :=
  ⟨fun P => ⟨2, stgG 2 5 (gGr s P)⟩, continuous_sigmaMk.comp ((Union.continuous_stg _ 5).comp
    (continuous_gGr.comp (continuous_const.prodMk continuous_id) :))⟩

theorem rotMap_homotopic : (rotMap 0).Homotopic (rotMap 1) :=
  ⟨⟨⟨fun p => ⟨2, stgG 2 5 (gGr p.1 p.2)⟩, continuous_sigmaMk.comp ((Union.continuous_stg _ 5).comp
    (continuous_gGr.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) :))⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

/-! ### The two ends -/

theorem cS_zero : cS 0 = 1 := by simp [cS]
theorem sS_zero : sS 0 = 0 := by simp [sS]
theorem cS_one : cS 1 = 0 := by simp [cS, Real.cos_pi_div_two]
theorem sS_one : sS 1 = 1 := by simp [sS, Real.sin_pi_div_two]

/-- The entries of `Q₁ = P ⊗ P + A` at the stage four. -/
theorem hopfM_one_apply (P : Grass 1 2) (i j : Fin 4) :
    hopfM 1 P.1 i j = ppF P.1 i j + wv i * star (wv j) := by
  rw [hopfM, submatrix_apply, qt_one_two P.2.1.isIdempotentElem.eq (trace_grass12 P)]
  have hi := i.2
  have hj := j.2
  simp only [Matrix.add_apply, kroneckerMap_apply, antiM, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, swapM,
    e4, Equiv.coe_fn_symm_mk, ppF, wv, star_rr]
  rw [dite_eq_left ⟨hi, hj⟩]
  congr 1
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp [Prod.ext_iff, Fin.ext_iff, rr_sq, conj_rr] <;> norm_num

theorem hopfMap_one_eq : hopfMap 1 = rotMap 0 := by
  refine ContinuousMap.ext fun P => ?_
  refine sig_val_eq rfl ?_
  funext i j
  change padG 2 4 (hopfGr ((1 : I) : ℝ) P) i j = padG 2 5 (gGr ((0 : I) : ℝ) P) i j
  rw [Set.Icc.coe_one, Set.Icc.coe_zero]
  by_cases hi : i < 4 <;> by_cases hj : j < 4
  · simp only [padG, hi, hj, show i < 5 by omega, show j < 5 by omega, dite_true, hopfGr, gGr, gM, gF]
    rw [hopfM_one_apply P ⟨i, hi⟩ ⟨j, hj⟩]
    simp [vs, cS_zero, sS_zero]
  · by_cases hj5 : j < 5
    · have : j = 4 := by omega
      subst this
      simp [padG, hi, show i < 5 by omega, gGr, gM, gF, ppF, vs, wv, cS_zero, sS_zero]
    · simp [padG, hj, hj5]
  · by_cases hi5 : i < 5
    · have : i = 4 := by omega
      subst this
      simp [padG, gGr, gM, gF, ppF, vs, wv, cS_zero, sS_zero]
      try (split_ifs <;> simp)
    · simp [padG, hi, hi5]
  · by_cases hi5 : i < 5
    · have : i = 4 := by omega
      subst this
      simp [padG, gGr, gM, gF, ppF, vs, wv, cS_zero, sS_zero]
      try (split_ifs <;> simp)
    · simp [padG, hi, hi5]

/-! ### Reindexing the end of the rotation -/

/-- The coordinate map: `c < 4 ↦ 2·pair(c/2, c%2)`, `4 ↦ 1`, `c ≥ 5 ↦ 2c + 7`. -/
def rotσ (c : ℕ) : ℕ := if c < 4 then 2 * Nat.pair (c / 2) (c % 2) else if c = 4 then 1 else 2 * c + 7

theorem rotσ_injective : Injective rotσ := by
  intro a b h
  unfold rotσ at h
  split_ifs at h with ha hb hb hb' ha' hb hb ha' hb'
  all_goals first | omega | skip
  · have h1 : Nat.pair (a / 2) (a % 2) = Nat.pair (b / 2) (b % 2) := by omega
    have := congrArg Nat.unpair h1
    simp only [Nat.unpair_pair, Prod.mk.injEq] at this
    omega

/-- **The end of the rotation is a coordinate reindexing of `H ⊗ H ⊕ ℂ`.** -/
theorem rotMap_one_homotopic : (rotMap 1).Homotopic (sumS (tensS hopfLine hopfLine) lineS) := by
  refine homotopic_of_inj rotσ rotσ_injective _ _ (fun x => rfl) (fun x Ii Jj hIJ => ?_) (fun x a b => ?_)
  · -- vanishing off the image
    have hl : lineG.1 = fun i j : ℕ => if i = 0 ∧ j = 0 then (1 : ℂ) else 0 :=
      funext fun i => funext fun j => trivPlane_one_val' i j
    change ilGfun (tensZ (padG 1 2 x) (padG 1 2 x)) lineG.1 Ii Jj = 0
    rw [hl]
    by_contra hne
    have hI : ∃ a, rotσ a = Ii := by
      unfold ilGfun at hne
      split_ifs at hne with h1 h2 h2
      · unfold tensZ at hne
        have hx1 : (Nat.unpair (Ii / 2)).1 < 2 := by
          by_contra h; apply hne
          rw [padG_zero_of_left x (show 2 ≤ (Nat.unpair (Ii / 2)).1 by omega) (Nat.unpair (Jj / 2)).1, zero_mul]
        have hx2 : (Nat.unpair (Ii / 2)).2 < 2 := by
          by_contra h; apply hne
          rw [padG_zero_of_left x (show 2 ≤ (Nat.unpair (Ii / 2)).2 by omega) (Nat.unpair (Jj / 2)).2, mul_zero]
        refine ⟨2 * (Nat.unpair (Ii / 2)).1 + (Nat.unpair (Ii / 2)).2, ?_⟩
        rw [rotσ, ite_eq_left (by omega), show (2 * (Nat.unpair (Ii / 2)).1 + (Nat.unpair (Ii / 2)).2) / 2 =
          (Nat.unpair (Ii / 2)).1 by omega, show (2 * (Nat.unpair (Ii / 2)).1 + (Nat.unpair (Ii / 2)).2) % 2 =
          (Nat.unpair (Ii / 2)).2 by omega, Nat.pair_unpair]
        omega
      · exact absurd rfl hne
      · exact absurd rfl hne
      · simp only at hne
        split_ifs at hne with h3
        · exact ⟨4, by rw [rotσ]; simp; omega⟩
        · exact absurd rfl hne
    have hJ : ∃ a, rotσ a = Jj := by
      unfold ilGfun at hne
      split_ifs at hne with h1 h2 h2
      · unfold tensZ at hne
        have hx1 : (Nat.unpair (Jj / 2)).1 < 2 := by
          by_contra h; apply hne
          rw [padG_zero_of_right x (Nat.unpair (Ii / 2)).1 (show 2 ≤ (Nat.unpair (Jj / 2)).1 by omega), zero_mul]
        have hx2 : (Nat.unpair (Jj / 2)).2 < 2 := by
          by_contra h; apply hne
          rw [padG_zero_of_right x (Nat.unpair (Ii / 2)).2 (show 2 ≤ (Nat.unpair (Jj / 2)).2 by omega), mul_zero]
        refine ⟨2 * (Nat.unpair (Jj / 2)).1 + (Nat.unpair (Jj / 2)).2, ?_⟩
        rw [rotσ, ite_eq_left (by omega), show (2 * (Nat.unpair (Jj / 2)).1 + (Nat.unpair (Jj / 2)).2) / 2 =
          (Nat.unpair (Jj / 2)).1 by omega, show (2 * (Nat.unpair (Jj / 2)).1 + (Nat.unpair (Jj / 2)).2) % 2 =
          (Nat.unpair (Jj / 2)).2 by omega, Nat.pair_unpair]
        omega
      · exact absurd rfl hne
      · exact absurd rfl hne
      · simp only at hne
        split_ifs at hne with h3
        · exact ⟨4, by rw [rotσ]; simp; omega⟩
        · exact absurd rfl hne
    rcases hIJ with h | h
    · obtain ⟨a, ha⟩ := hI; exact h a ha
    · obtain ⟨a, ha⟩ := hJ; exact h a ha
  · -- values on the image
    have hl : lineG.1 = fun i j : ℕ => if i = 0 ∧ j = 0 then (1 : ℂ) else 0 :=
      funext fun i => funext fun j => trivPlane_one_val' i j
    change ilGfun (tensZ (padG 1 2 x) (padG 1 2 x)) lineG.1 (rotσ a) (rotσ b) = padG 2 5 (gGr ((1 : I) : ℝ) x) a b
    rw [Set.Icc.coe_one, hl]
    unfold rotσ
    by_cases ha : a < 4 <;> by_cases hb : b < 4
    · simp only [ha, hb, ite_true, ilGfun, Nat.mul_mod_right, ite_true, show 2 * Nat.pair (a / 2) (a % 2) / 2 =
        Nat.pair (a / 2) (a % 2) by omega, show 2 * Nat.pair (b / 2) (b % 2) / 2 = Nat.pair (b / 2) (b % 2) by omega,
        tensZ, Nat.unpair_pair]
      simp [padG, ha, hb, show a < 5 by omega, show b < 5 by omega, show a / 2 < 2 by omega,
        show b / 2 < 2 by omega, show a % 2 < 2 by omega, show b % 2 < 2 by omega, gGr, gM, gF, ppF, vs, wv,
        cS_one, sS_one, show a ≠ 4 by omega]
    · by_cases hb4 : b = 4
      · subst hb4
        simp [ha, ilGfun, padG, show a < 5 by omega, gGr, gM, gF, ppF, vs, wv, cS_one, sS_one, show a ≠ 4 by omega]
      · have hb5 : ¬ b < 5 := by omega
        simp [ha, hb, hb4, ilGfun, padG, hb5, show (2 * b + 7) % 2 = 1 by omega]
    · by_cases ha4 : a = 4
      · subst ha4
        simp [hb, ilGfun, padG, show b < 5 by omega, gGr, gM, gF, ppF, vs, wv, cS_one, sS_one, show b ≠ 4 by omega]
      · have ha5 : ¬ a < 5 := by omega
        simp [ha, hb, ha4, ilGfun, padG, ha5, show (2 * a + 7) % 2 = 1 by omega]
    · by_cases ha4 : a = 4 <;> by_cases hb4 : b = 4
      · subst ha4; subst hb4
        simp [ilGfun, padG, gGr, gM, gF, ppF, vs, wv, cS_one, sS_one]
      · have hb5 : ¬ b < 5 := by omega
        subst ha4
        simp [hb, hb4, ilGfun, padG, hb5, show (2 * b + 7) % 2 = 1 by omega, show (2 * b + 7) / 2 ≠ 0 by omega]
      · have ha5 : ¬ a < 5 := by omega
        subst hb4
        simp [ha, ha4, ilGfun, padG, ha5, show (2 * a + 7) % 2 = 1 by omega, show (2 * a + 7) / 2 ≠ 0 by omega]
      · have ha5 : ¬ a < 5 := by omega
        simp [ha, ha4, hb, hb4, ilGfun, padG, ha5, show (2 * a + 7) % 2 = 1 by omega,
          show (2 * b + 7) % 2 = 1 by omega, show (2 * a + 7) / 2 ≠ 0 by omega]

/-- **The Hopf relation** `[H] + [H] = [H] * [H] + 1` in `VectS (ℂP¹)`. -/
theorem hopf_relation :
    (⟦hopfLine⟧ : VectS (Grass 1 2)) + ⟦hopfLine⟧ = ⟦hopfLine⟧ * ⟦hopfLine⟧ + 1 := by
  change (⟦sumS hopfLine hopfLine⟧ : VectS (Grass 1 2)) = ⟦sumS (tensS hopfLine hopfLine) lineS⟧
  rw [← hopfMap_zero]
  refine Quotient.sound (hopfMap_homotopic.trans ?_)
  rw [hopfMap_one_eq]
  exact rotMap_homotopic.trans rotMap_one_homotopic

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Hopf
