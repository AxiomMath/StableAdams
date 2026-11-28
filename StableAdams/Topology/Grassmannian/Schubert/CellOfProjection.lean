module

public import StableAdams.Topology.Grassmannian.Schubert.FramedCells
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Schubert cell of a projection

`sig n N P` is the Schubert cell containing `P ∈ Grass n N`: for `P` of size `N + 1`, the old cell
of `tl P` when the corner `Pₙₙ` vanishes, and otherwise the new cell over `π P`.

* `sig_phiC`: the open cube of `c` lands in the cell `c`;
* `dim_sig_mono`: for `P ≤ Q` of ranks `n`, `n + 1`, `dim σ(Q) + 2 + 2n ≤ dim σ(P) + 2N`;
* `dim_sig_lt`: the boundary sphere of `c` lands in cells of smaller dimension;
* `phiC_injOn`: the characteristic maps are injective on the open cube;
* `exists_phiC_eq`: every projection lies in the open cube of its own cell.
-/

noncomputable section

open Matrix Metric Set StableAdams.ConnectiveComplexKTheory.KGeom
open scoped ComplexOrder

namespace StableAdams.SectionedFibrationClassification.Schubert

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ

/-! ### Auxiliary facts -/

/-- The unique cell of `Grass 0 N`. -/
def pt0 : (N : ℕ) → SCell 0 N
  | 0 => ()
  | _ + 1 => ()

instance (N : ℕ) : Subsingleton (SCell 0 N) := by
  cases N <;> exact (inferInstance : Subsingleton Unit)

theorem dim_zero (N : ℕ) (c : SCell 0 N) : dim 0 N c = 0 := by cases N <;> rfl

theorem le_of_mem_grass {n N : ℕ} {P : Mat N} (h : P ∈ Grass n N) : n ≤ N := by
  by_contra hc
  exact (grass_empty (n := n) (N := N) (by omega)).false ⟨P, h⟩

theorem frame_mul_zero {n N : ℕ} {B : Mat N} {K : Matrix (Fin N) (Fin n) ℂ} (h1 : Kᴴ * K = 1)
    (h2 : B + K * Kᴴ = 1) : B * K = 0 := by
  rw [eq_sub_of_add_eq h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one,
    sub_self]

theorem ballI {n N : ℕ} (c : SCell n N) {x : Fin (dim n N c + 2 * (N - n)) → ℝ} :
    x ∈ ball 0 1 ↔ xf c x ∈ ball 0 1 ∧ xs c x ∈ ball 0 1 := mem_ball_iff_fst_snd

theorem cballI {n N : ℕ} (c : SCell n N) {x : Fin (dim n N c + 2 * (N - n)) → ℝ} :
    x ∈ closedBall 0 1 ↔ xf c x ∈ closedBall 0 1 ∧ xs c x ∈ closedBall 0 1 :=
  mem_closedBall_iff_fst_snd

theorem dot_euclid {k : ℕ} (e : EuclideanSpace ℂ (Fin k)) :
    star (fun j => e j) ⬝ᵥ (fun j => e j) = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-! ### The cell index -/

/-- **The Schubert cell of a projection.** -/
def sig : (n N : ℕ) → (P : Mat N) → P ∈ Grass n N → SCell n N
  | 0, N, _, _ => pt0 N
  | n + 1, 0, P, h => ((grass_empty (n := n + 1) (N := 0) (Nat.succ_pos n)).false ⟨P, h⟩).elim
  | n + 1, N + 1, P, h =>
      if h0 : cor P = 0 then Sum.inl (sig (n + 1) N (tl P) (tl_mem h h0))
      else Sum.inr (sig n N (piM P) (piM_mem h h0))

theorem sig_congr {n N : ℕ} {P P' : Mat N} (e : P = P') (h : P ∈ Grass n N) (h' : P' ∈ Grass n N) :
    sig n N P h = sig n N P' h' := by subst e; rfl

theorem sig_pos {n N : ℕ} {P : Mat (N + 1)} (h : P ∈ Grass (n + 1) (N + 1)) (h0 : cor P = 0) :
    sig (n + 1) (N + 1) P h = Sum.inl (sig (n + 1) N (tl P) (tl_mem h h0)) := by
  rw [sig, dite_eq_left_of_eq_true (eq_true h0)]

theorem sig_neg {n N : ℕ} {P : Mat (N + 1)} (h : P ∈ Grass (n + 1) (N + 1)) (h0 : cor P ≠ 0) :
    sig (n + 1) (N + 1) P h = Sum.inr (sig n N (piM P) (piM_mem h h0)) := by
  rw [sig, dite_eq_right_of_eq_false (eq_false h0)]

theorem sig_inl_phi {n N : ℕ} (c : SCell (n + 1) N) {x : Fin (dim (n + 1) (N + 1) (Sum.inl c)) → ℝ}
    (hx : x ∈ closedBall 0 1) (h : phiC (n + 1) (N + 1) (Sum.inl c) x ∈ Grass (n + 1) (N + 1)) :
    sig (n + 1) (N + 1) (phiC (n + 1) (N + 1) (Sum.inl c) x) h =
      Sum.inl (sig (n + 1) N (phiC (n + 1) N c x) (phiC_mem c hx)) := by
  have h0 : cor (phiC (n + 1) (N + 1) (Sum.inl c) x) = 0 := by rw [phiC_inl]; exact cor_AA _
  rw [sig_pos h h0, sig_congr (by rw [phiC_inl, tl_AA]) _ (phiC_mem c hx)]

theorem cor_phiC_inr {n N : ℕ} (c : SCell n N) (x : Fin (dim (n + 1) (N + 1) (Sum.inr c)) → ℝ) :
    cor (phiC (n + 1) (N + 1) (Sum.inr c) x) = ((sv (xs c x) * sv (xs c x) : ℝ) : ℂ) := by
  rw [phiC_inr, cor_AA_add_outer, vsnoc_last, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

theorem piM_phiC_inr {n N : ℕ} (c : SCell n N) {x : Fin (dim (n + 1) (N + 1) (Sum.inr c)) → ℝ}
    (hx : xs c x ∈ ball 0 1) :
    piM (phiC (n + 1) (N + 1) (Sum.inr c) x) = phiC n N c (xf c x) := by
  rw [phiC_inr]
  exact piM_AA_add_outer _ _ (vsnoc_last _ _) (sv_pos hx).ne'

theorem sig_inr_phi {n N : ℕ} (c : SCell n N) {x : Fin (dim (n + 1) (N + 1) (Sum.inr c)) → ℝ}
    (hx1 : xf c x ∈ closedBall 0 1) (hx2 : xs c x ∈ ball 0 1)
    (h : phiC (n + 1) (N + 1) (Sum.inr c) x ∈ Grass (n + 1) (N + 1)) :
    sig (n + 1) (N + 1) (phiC (n + 1) (N + 1) (Sum.inr c) x) h =
      Sum.inr (sig n N (phiC n N c (xf c x)) (phiC_mem c hx1)) := by
  have hs := sv_pos hx2
  have h0 : cor (phiC (n + 1) (N + 1) (Sum.inr c) x) ≠ 0 := by
    rw [cor_phiC_inr]
    exact Complex.ofReal_ne_zero.2 (mul_pos hs hs).ne'
  rw [sig_neg h h0, sig_congr (piM_phiC_inr c hx2) _ (phiC_mem c hx1)]

/-! ### The open cube lands in its cell -/

theorem sig_phiC : (n N : ℕ) → (c : SCell n N) → ∀ x ∈ ball (0 : Fin (dim n N c) → ℝ) 1,
    ∀ h : phiC n N c x ∈ Grass n N, sig n N (phiC n N c x) h = c
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | _ + 1, 0, c, _, _, _ => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c, x, hx, h => by
    rw [sig_inl_phi c (ball_subset_closedBall hx) h, sig_phiC (n + 1) N c x hx]
  | n + 1, N + 1, Sum.inr c, x, hx, h => by
    have hx' := (ballI c).1 hx
    rw [sig_inr_phi c (ball_subset_closedBall hx'.1) hx'.2 h, sig_phiC n N c _ hx'.1]

/-! ### Monotonicity of the cell dimension -/

theorem dim_sig_mono : (N : ℕ) → ∀ (n : ℕ) (P Q : Mat N) (hP : P ∈ Grass n N)
    (hQ : Q ∈ Grass (n + 1) N), Q * P = P →
    dim (n + 1) N (sig (n + 1) N Q hQ) + 2 + 2 * n ≤ dim n N (sig n N P hP) + 2 * N
  | 0, n, _, Q, _, hQ, _ => ((grass_empty (n := n + 1) (N := 0) (Nat.succ_pos n)).false ⟨Q, hQ⟩).elim
  | N + 1, 0, P, Q, hP, hQ, _ => by
    rw [dim_zero]
    by_cases hq : cor Q = 0
    · rw [sig_pos hQ hq]
      simp only [dim_inl]
      have := dim_sig_mono N 0 0 (tl Q) ((grass_zero N 0).2 rfl) (tl_mem hQ hq) (Matrix.mul_zero _)
      rw [dim_zero] at this
      omega
    · rw [sig_neg hQ hq]
      simp only [dim_inr, dim_zero]
      omega
  | N + 1, m + 1, P, Q, hP, hQ, hle => by
    have pP := proj_of_mem hP
    have pQ := proj_of_mem hQ
    by_cases hq : cor Q = 0
    · have hp := cor_eq_zero_of_le pP pQ hle hq
      rw [sig_pos hQ hq, sig_pos hP hp]
      simp only [dim_inl]
      have := dim_sig_mono N (m + 1) (tl P) (tl Q) (tl_mem hP hp) (tl_mem hQ hq)
        (tl_le_of_cor_zero pP pQ hle hq)
      omega
    · by_cases hp : cor P = 0
      · rw [sig_neg hQ hq, sig_pos hP hp]
        simp only [dim_inl, dim_inr]
        have e : piM Q = tl P := (eq_of_le_of_trace (proj_of_mem (tl_mem hP hp))
          (proj_of_mem (piM_mem hQ hq)) (piM_le_tl pP pQ hle hq hp)
          (by rw [(mem_grass_iff.1 (tl_mem hP hp)).2.2, (mem_grass_iff.1 (piM_mem hQ hq)).2.2])).symm
        rw [sig_congr e _ (tl_mem hP hp)]
        have := le_of_mem_grass (tl_mem hP hp)
        omega
      · rw [sig_neg hQ hq, sig_neg hP hp]
        simp only [dim_inr]
        have := dim_sig_mono N m (piM P) (piM Q) (piM_mem hP hp) (piM_mem hQ hq)
          (piM_le_piM pP pQ hle hq hp)
        have := le_of_mem_grass (piM_mem hQ hq)
        omega

/-! ### The boundary sphere lands in smaller cells -/

theorem sphere_cases {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ sphere (0 : Fin d → ℝ) 1) :
    x ∈ closedBall (0 : Fin d → ℝ) 1 ∧ x ∉ ball (0 : Fin d → ℝ) 1 :=
  CellSys.sphere_iff.1 hx

theorem dim_sig_lt : (n N : ℕ) → (c : SCell n N) → ∀ x ∈ sphere (0 : Fin (dim n N c) → ℝ) 1,
    ∀ h : phiC n N c x ∈ Grass n N, dim n N (sig n N (phiC n N c x) h) < dim n N c
  | 0, N, c, x, hx, _ => by
    exfalso
    have : Subsingleton (Fin (dim 0 N c) → ℝ) := by rw [dim_zero]; infer_instance
    have h1 := mem_sphere_zero_iff_norm.1 hx
    rw [Subsingleton.elim x 0, norm_zero] at h1
    exact zero_ne_one h1
  | _ + 1, 0, c, _, _, _ => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c, x, hx, h => by
    rw [sig_inl_phi c (sphere_subset_closedBall hx) h, dim_inl]
    change _ < dim (n + 1) N c
    exact dim_sig_lt (n + 1) N c x hx _
  | n + 1, N + 1, Sum.inr c, x, hx, h => by
    have hc := (cballI c).1 (sphere_subset_closedBall hx)
    have hnb : ¬ (xf c x ∈ ball (0 : Fin (dim n N c) → ℝ) 1 ∧ xs c x ∈ ball (0 : Fin (2 * (N - n)) → ℝ) 1) :=
      fun h' => (sphere_cases hx).2 ((ballI c).2 h')
    have hle : ∀ h', dim n N (sig n N (phiC n N c (xf c x)) h') ≤ dim n N c := fun h' => by
      by_cases hb : xf c x ∈ ball (0 : Fin (dim n N c) → ℝ) 1
      · rw [sig_phiC n N c _ hb]
      · exact (dim_sig_lt n N c _ (CellSys.sphere_iff.2 ⟨hc.1, hb⟩) h').le
    by_cases h2 : xs c x ∈ ball (0 : Fin (2 * (N - n)) → ℝ) 1
    · have h1 : xf c x ∉ ball (0 : Fin (dim n N c) → ℝ) 1 := fun h1 => hnb ⟨h1, h2⟩
      rw [sig_inr_phi c hc.1 h2 h, dim_inr, dim_inr]
      have := dim_sig_lt n N c _ (CellSys.sphere_iff.2 ⟨hc.1, h1⟩) (phiC_mem c hc.1)
      omega
    · have hs : sv (xs c x) = 0 := sv_eq_zero hc.2 h2
      obtain ⟨h1K, h2K⟩ := frame_cell n N c (xf c x) hc.1
      set B := phiC n N c (xf c x) with hB
      set u := frC n N c (xf c x) *ᵥ yv (xs c x) with hu
      have e : phiC (n + 1) (N + 1) (Sum.inr c) x = AA (B + outer u) := by
        rw [phiC_inr, hs, Complex.ofReal_zero, outer_vsnoc_zero, AA_add]
      have hQ : B + outer u ∈ Grass (n + 1) N := AA_mem_iff.1 (e ▸ h)
      have hB' : B ∈ Grass n N := phiC_mem c hc.1
      have hQB : (B + outer u) * B = B := by
        have hBu : B *ᵥ u = 0 := by
          rw [hu, mulVec_mulVec, frame_mul_zero h1K h2K, zero_mulVec]
        have hBu' : star u ᵥ* B = 0 := by
          have := congrArg star hBu
          rwa [star_mulVec, (proj_of_mem hB').2, star_zero] at this
        rw [Matrix.add_mul, (proj_of_mem hB').1, outer_mul, hBu']
        have : vecMulVec u (0 : Fin N → ℂ) = 0 := by ext; simp [vecMulVec_apply]
        rw [this, add_zero]
      have hsig : sig (n + 1) (N + 1) (phiC (n + 1) (N + 1) (Sum.inr c) x) h =
          Sum.inl (sig (n + 1) N (B + outer u) hQ) := by
        have h0 : cor (AA (B + outer u)) = 0 := cor_AA _
        rw [sig_congr e h (AA_mem_iff.2 hQ), sig_pos _ h0, sig_congr (tl_AA _) _ hQ]
      rw [hsig, dim_inl, dim_inr]
      have hm := dim_sig_mono N n B (B + outer u) hB' hQ hQB
      have := hle hB'
      have := le_of_mem_grass hQ
      omega

/-! ### Injectivity on the open cube -/

theorem outer_inj_of_pos {m : ℕ} {v v' : Fin (m + 1) → ℂ} {s s' : ℝ} (hv : v (Fin.last m) = s)
    (hv' : v' (Fin.last m) = s') (hs : 0 < s) (hs' : 0 < s') (h : outer v = outer v') : v = v' := by
  have hll := congrFun (congrFun h (Fin.last m)) (Fin.last m)
  simp only [outer, vecMulVec_apply, Pi.star_apply, hv, hv', Complex.star_def, Complex.conj_ofReal]
    at hll
  have hss : s = s' := by
    have : s * s = s' * s' := by exact_mod_cast hll
    nlinarith
  subst hss
  ext i
  have hi := congrFun (congrFun h i) (Fin.last m)
  simp only [outer, vecMulVec_apply, Pi.star_apply, hv, hv', Complex.star_def, Complex.conj_ofReal]
    at hi
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') hi

theorem phiC_injOn : (n N : ℕ) → (c : SCell n N) → InjOn (phiC n N c) (ball 0 1)
  | 0, N, c => fun x _ y _ _ => by
    have : Subsingleton (Fin (dim 0 N c) → ℝ) := by rw [dim_zero]; infer_instance
    exact Subsingleton.elim x y
  | _ + 1, 0, c => (c : Empty).elim
  | n + 1, N + 1, Sum.inl c => fun x hx y hy h => by
    rw [phiC_inl, phiC_inl] at h
    exact phiC_injOn (n + 1) N c hx hy (AA_injective h)
  | n + 1, N + 1, Sum.inr c => fun x hx y hy h => by
    have hx' := (ballI c).1 hx
    have hy' := (ballI c).1 hy
    have e1 : phiC n N c (xf c x) = phiC n N c (xf c y) := by
      have := congrArg piM h
      rwa [piM_phiC_inr c hx'.2, piM_phiC_inr c hy'.2] at this
    have hxf : xf c x = xf c y := phiC_injOn n N c hx'.1 hy'.1 e1
    rw [phiC_inr, phiC_inr, hxf, add_right_inj] at h
    have hv := outer_inj_of_pos (vsnoc_last _ _) (vsnoc_last _ _) (sv_pos hx'.2) (sv_pos hy'.2) h
    have hK := congrArg (fun v : Fin (N + 1) → ℂ => fun i : Fin N => v i.castSucc) hv
    simp only [vsnoc_castSucc] at hK
    have h1K := (frame_cell n N c (xf c y) (ball_subset_closedBall hy'.1)).1
    have hyy : yv (xs c x) = yv (xs c y) := by
      have := congrArg (fun v => (frC n N c (xf c y))ᴴ *ᵥ v) hK
      simp only [mulVec_mulVec, h1K, one_mulVec] at this
      exact this
    exact eq_of_fst_snd hxf (yv_injective hyy)

/-! ### Every projection lies in the open cube of its cell -/

theorem vsnoc_eta {m : ℕ} (w : Fin (m + 1) → ℂ) : vsnoc (fun i => w i.castSucc) (w (Fin.last m)) = w := by
  ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem exists_phiC_eq : (n N : ℕ) → ∀ (P : Mat N) (h : P ∈ Grass n N),
    ∃ x ∈ ball (0 : Fin (dim n N (sig n N P h)) → ℝ) 1, phiC n N (sig n N P h) x = P
  | 0, N, P, h => ⟨0, mem_ball_self one_pos, by rw [phiC_zero, ((grass_zero N P).1 h)]⟩
  | n + 1, 0, P, h => ((grass_empty (n := n + 1) (N := 0) (Nat.succ_pos n)).false ⟨P, h⟩).elim
  | n + 1, N + 1, P, h => by
    have pP := proj_of_mem h
    by_cases h0 : cor P = 0
    · obtain ⟨x, hx, hpx⟩ := exists_phiC_eq (n + 1) N (tl P) (tl_mem h h0)
      rw [sig_pos h h0]
      refine ⟨x, hx, ?_⟩
      change AA (phiC (n + 1) N _ x) = P
      rw [hpx, ← eq_AA_tl pP h0]
    · obtain ⟨x1, hx1, hpx1⟩ := exists_phiC_eq n N (piM P) (piM_mem h h0)
      rw [sig_neg h h0]
      generalize hc : sig n N (piM P) (piM_mem h h0) = c at x1 hx1 hpx1
      obtain ⟨h1K, h2K⟩ := frame_cell n N c x1 (ball_subset_closedBall hx1)
      set K := frC n N c x1
      set w := lc P
      -- the corner is a positive real
      set r : ℝ := ∑ i, ‖w i‖ ^ 2 with hr
      have hrp : (r : ℂ) = cor P := by
        rw [← dot_lc pP, hr, dotProduct]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
      have hr0 : 0 < r := by
        have : 0 ≤ r := Finset.sum_nonneg fun i _ => by positivity
        refine lt_of_le_of_ne this fun h' => h0 ?_
        rw [← hrp, ← h', Complex.ofReal_zero]
      set t := Real.sqrt r with ht
      have htp : 0 < t := Real.sqrt_pos.2 hr0
      have htt : t * t = r := Real.mul_self_sqrt hr0.le
      have hwl : w (Fin.last N) = (r : ℂ) := hrp.symm ▸ rfl
      set u : Fin N → ℂ := fun i => (t : ℂ)⁻¹ * w i.castSucc with hu
      set yy : Fin (N - n) → ℂ := Kᴴ *ᵥ u with hyy
      -- `B u = 0`
      have hBw : phiC n N c x1 *ᵥ (fun i => w i.castSucc) = 0 := by
        have := AA_piM_mulVec_lc pP h0
        rw [← vsnoc_eta (lc P), AA_mulVec_vsnoc] at this
        have := congrArg (fun v : Fin (N + 1) → ℂ => fun i : Fin N => v i.castSucc) this
        simp only [vsnoc_castSucc] at this
        rw [hpx1]; exact this
      have hBu : phiC n N c x1 *ᵥ u = 0 := by
        have : u = (t : ℂ)⁻¹ • (fun i => w i.castSucc) := by ext i; simp [hu]
        rw [this, mulVec_smul, hBw, smul_zero]
      have hKy : K *ᵥ yy = u := by
        rw [hyy, mulVec_mulVec, eq_sub_of_add_eq' h2K, sub_mulVec, one_mulVec, hBu, sub_zero]
      -- the norm of `yy`
      have hdotw : star (fun i : Fin N => w i.castSucc) ⬝ᵥ (fun i => w i.castSucc) = ((r - r * r : ℝ) : ℂ) := by
        have := dot_lc pP
        rw [dotProduct, Fin.sum_univ_castSucc] at this
        rw [dotProduct]
        simp only [Pi.star_apply] at this ⊢
        have hl : star (lc P (Fin.last N)) * lc P (Fin.last N) = ((r * r : ℝ) : ℂ) := by
          change star (w (Fin.last N)) * w (Fin.last N) = _
          rw [hwl, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        rw [hl, ← hrp] at this
        rw [show ((r - r * r : ℝ) : ℂ) = (r : ℂ) - ((r * r : ℝ) : ℂ) by push_cast; ring]
        exact eq_sub_of_add_eq this
      have hdoty : star yy ⬝ᵥ yy = ((1 - r : ℝ) : ℂ) := by
        have e1 : star yy ⬝ᵥ yy = star u ⬝ᵥ (K *ᵥ yy) := by
          rw [hyy, star_mulVec, conjTranspose_conjTranspose]
          simp only [dotProduct_mulVec]
        rw [e1, hKy]
        have e2 : star u ⬝ᵥ u = ((t * t)⁻¹ : ℝ) * (star (fun i : Fin N => w i.castSucc) ⬝ᵥ
            (fun i => w i.castSucc)) := by
          rw [dotProduct, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hu, Pi.star_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [e2, hdotw, htt]
        push_cast
        field_simp
      set e : EuclideanSpace ℂ (Fin (N - n)) := WithLp.toLp 2 yy with he
      have hne : ‖e‖ ^ 2 = 1 - r := by
        have := dot_euclid e
        have hy' : (fun j => e j) = yy := rfl
        rw [hy', hdoty] at this
        exact_mod_cast this.symm
      have hel : ‖e‖ < 1 := by
        have : ‖e‖ ^ 2 < 1 := by rw [hne]; linarith
        nlinarith [norm_nonneg e]
      set x2 := (ballC (N - n)).symm e with hx2
      have hbx2 : ballC (N - n) x2 = e := by rw [hx2, Homeomorph.apply_symm_apply]
      have hx2b : x2 ∈ ball (0 : Fin (2 * (N - n)) → ℝ) 1 := norm_ballC_lt.1 (by rw [hbx2]; exact hel)
      have hyv : yv x2 = yy := by
        ext j; simp only [yv, hbx2, he]
      have hsv : sv x2 = t := by rw [sv, hbx2, hne, sub_sub_cancel]
      obtain ⟨X, hX⟩ : ∃ X : Fin (dim (n + 1) (N + 1) (Sum.inr c)) → ℝ, X = Fin.append x1 x2 :=
        ⟨_, rfl⟩
      have h1 : xf c X = x1 := by rw [hX]; exact fstC_append x1 x2
      have h2 : xs c X = x2 := by rw [hX]; exact sndC_append x1 x2
      refine ⟨X, (ballI c).2 ⟨by rw [h1]; exact hx1, by rw [h2]; exact hx2b⟩, ?_⟩
      · rw [phiC_inr]
        rw [h1, h2, hyv, hsv, hKy, hpx1]
        have hv : vsnoc u (t : ℂ) = ((t⁻¹ : ℝ) : ℂ) • w := by
          ext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [vsnoc_last, Pi.smul_apply, hwl, smul_eq_mul, ← htt]
            have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 htp.ne'
            push_cast; field_simp
          · simp [hu]
        rw [hv, outer_smul]
        conv_rhs => rw [eq_AA_piM pP h0]
        congr 2
        rw [← hrp, ← htt]
        push_cast
        field_simp

end StableAdams.SectionedFibrationClassification.Schubert
