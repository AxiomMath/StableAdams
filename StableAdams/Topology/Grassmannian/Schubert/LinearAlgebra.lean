module

public import StableAdams.Topology.Grassmannian.Finite
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Linear algebra for the Schubert cells of the projection Grassmannians

For a self-adjoint idempotent `P` of size `N + 1` with last column `w = P eₙ` and corner
`p = Pₙₙ = ‖w‖²`:

* `p = 0` forces `P = diag(P', 0)` (`eq_AA_tl`), with `P' = tl P` in the same Grassmannian;
* `p ≠ 0` gives `P = diag(π P, 0) + p⁻¹ w w*` with `π P ∈ Grass (n-1) N` (`piM`, `eq_AA_piM`);
* the block maps `AA B = diag(B, 0)` (the matrices of `KGeom.aG`) and `blk K = diag(K, 1)`;
* frames: `Kᴴ K = 1` and `P + K Kᴴ = 1` put `P` in the Grassmannian (`mem_grass_of_frame`);
* the rotation frame `Rm y s` of the orthogonal complement of `(y, s)` in `ℂᵏ⁺¹`.
-/

noncomputable section

open Matrix StableAdams.ConnectiveComplexKTheory.KGeom
open scoped ComplexOrder

namespace StableAdams.SectionedFibrationClassification.Schubert

variable {N n k : ℕ}

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ

/-! ### Projections and traces -/

theorem mem_grass_iff {P : Mat N} :
    P ∈ Grass n N ↔ P * P = P ∧ Pᴴ = P ∧ P.trace = n := by
  constructor
  · rintro ⟨hp, hr⟩
    have h := isStarProjection_iff'.1 hp
    refine ⟨h.1, by rw [← star_eq_conjTranspose]; exact h.2, ?_⟩
    rw [← rank_eq_trace hp.isIdempotentElem, hr]
  · rintro ⟨h1, h2, h3⟩
    have hp : IsStarProjection P := isStarProjection_iff'.2 ⟨h1, by rw [star_eq_conjTranspose]; exact h2⟩
    refine ⟨hp, ?_⟩
    have := (rank_eq_trace hp.isIdempotentElem).trans h3
    exact_mod_cast this

theorem proj_of_mem {P : Mat N} (h : P ∈ Grass n N) : P * P = P ∧ Pᴴ = P :=
  ⟨(mem_grass_iff.1 h).1, (mem_grass_iff.1 h).2.1⟩

/-- `Pᵢⱼ = conj Pⱼᵢ` for a self-adjoint matrix. -/
theorem apply_eq_star {P : Mat N} (h : Pᴴ = P) (i j : Fin N) : P i j = star (P j i) := by
  conv_lhs => rw [← h]
  rw [conjTranspose_apply]

/-- **Projections below a projection of equal trace are equal.** -/
theorem eq_of_le_of_trace {E F : Mat N} (hE : E * E = E ∧ Eᴴ = E) (hF : F * F = F ∧ Fᴴ = F)
    (hFE : F * E = E) (ht : E.trace = F.trace) : E = F := by
  have hEF : E * F = E := by
    have := congrArg conjTranspose hFE
    rwa [conjTranspose_mul, hE.2, hF.2] at this
  have hD : F - E ∈ Grass 0 N := by
    refine mem_grass_iff.2 ⟨?_, ?_, ?_⟩
    · simp only [sub_mul, mul_sub, hE.1, hF.1, hFE, hEF]; abel
    · rw [conjTranspose_sub, hE.2, hF.2]
    · rw [trace_sub, ht, sub_self, Nat.cast_zero]
  have := (grass_zero N _).1 hD
  exact (sub_eq_zero.1 this).symm

/-- **Frames**: `Kᴴ K = 1` and `P + K Kᴴ = 1` with `k + n = N` put `P` in `Grass n N`. -/
theorem mem_grass_of_frame {P : Mat N} {K : Matrix (Fin N) (Fin k) ℂ} (hK : Kᴴ * K = 1)
    (hP : P + K * Kᴴ = 1) (hkn : k + n = N) : P ∈ Grass n N := by
  have hPe : P = 1 - K * Kᴴ := eq_sub_of_add_eq hP
  have hE : (K * Kᴴ) * (K * Kᴴ) = K * Kᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, hK, Matrix.one_mul]
  subst hPe
  refine mem_grass_iff.2 ⟨?_, ?_, ?_⟩
  · simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hE]; abel
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [trace_sub, trace_one, trace_mul_comm, hK, trace_one, Fintype.card_fin, Fintype.card_fin]
    rw [← hkn]; push_cast; ring

/-! ### The block maps -/

/-- `diag(B, 0)`, the matrix of `KGeom.aG`. -/
abbrev AA (B : Mat N) : Mat (N + 1) := appRow (appCol B)

/-- The top-left block. -/
def tl (P : Mat (N + 1)) : Mat N := P.submatrix Fin.castSucc Fin.castSucc

/-- The last column. -/
def lc (P : Mat (N + 1)) : Fin (N + 1) → ℂ := fun i => P i (Fin.last N)

/-- The corner entry. -/
def cor (P : Mat (N + 1)) : ℂ := P (Fin.last N) (Fin.last N)

/-- The outer product `v v*`. -/
def outer {m : ℕ} (v : Fin m → ℂ) : Mat m := vecMulVec v (star v)

/-- `(u, s)`. -/
def vsnoc {m : ℕ} (u : Fin m → ℂ) (s : ℂ) : Fin (m + 1) → ℂ := fun i => Fin.lastCases s u i

@[simp] theorem vsnoc_last {m : ℕ} (u : Fin m → ℂ) (s : ℂ) : vsnoc u s (Fin.last m) = s := by
  simp [vsnoc]

@[simp] theorem vsnoc_castSucc {m : ℕ} (u : Fin m → ℂ) (s : ℂ) (i : Fin m) :
    vsnoc u s i.castSucc = u i := by simp [vsnoc]

@[simp] theorem tl_apply (P : Mat (N + 1)) (i j : Fin N) : tl P i j = P i.castSucc j.castSucc := rfl

@[simp] theorem tl_AA (B : Mat N) : tl (AA B) = B := by ext i j; simp [tl]

theorem AA_injective : Function.Injective (AA : (Mat N) → Mat (N + 1)) := fun B C h => by
  rw [← tl_AA B, h, tl_AA]

theorem AA_mul (B C : Mat N) : AA B * AA C = AA (B * C) := by
  rw [appRow_mul, appCol_mul_appRow, mul_appCol]

theorem AA_conjTranspose (B : Mat N) : (AA B)ᴴ = AA Bᴴ := by
  rw [appRow_conjTranspose, appCol_conjTranspose, ← appRow_appCol]

theorem AA_add (B C : Mat N) : AA (B + C) = AA B + AA C := by
  ext i j; refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem trace_AA (B : Mat N) : (AA B).trace = B.trace := trace_appRow_appCol B

theorem AA_mem_iff {B : Mat N} : AA B ∈ Grass n (N + 1) ↔ B ∈ Grass n N := by
  simp only [mem_grass_iff, AA_mul, AA_conjTranspose, trace_AA, AA_injective.eq_iff]

@[simp] theorem lc_AA (B : Mat N) : lc (AA B) = 0 := by
  ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [lc]

@[simp] theorem cor_AA (B : Mat N) : cor (AA B) = 0 := by simp [cor]

theorem AA_mulVec_vsnoc (B : Mat N) (u : Fin N → ℂ) (s : ℂ) :
    AA B *ᵥ vsnoc u s = vsnoc (B *ᵥ u) 0 := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

theorem outer_vsnoc_zero (u : Fin N → ℂ) : outer (vsnoc u 0) = AA (outer u) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [outer, vecMulVec_apply]

theorem outer_conjTranspose {m : ℕ} (v : Fin m → ℂ) : (outer v)ᴴ = outer v := by
  rw [outer, conjTranspose_vecMulVec, star_star]

theorem outer_mul_outer {m : ℕ} (v : Fin m → ℂ) : outer v * outer v = (star v ⬝ᵥ v) • outer v := by
  rw [outer, vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

theorem trace_outer {m : ℕ} (v : Fin m → ℂ) : (outer v).trace = star v ⬝ᵥ v := by
  rw [outer, trace_vecMulVec, dotProduct_comm]

theorem mul_outer {m : ℕ} (M : Mat m) (v : Fin m → ℂ) : M * outer v = vecMulVec (M *ᵥ v) (star v) :=
  mul_vecMulVec _ _ _

theorem outer_mul {m : ℕ} (M : Mat m) (v : Fin m → ℂ) : outer v * M = vecMulVec v (star v ᵥ* M) :=
  vecMulVec_mul _ _ _

theorem outer_smul {m : ℕ} (v : Fin m → ℂ) (s : ℝ) : outer ((s : ℂ) • v) = ((s : ℂ) * s) • outer v := by
  ext i j
  simp [outer, vecMulVec_apply]
  ring

theorem conj_outer {m l : ℕ} (M : Matrix (Fin m) (Fin l) ℂ) (v : Fin l → ℂ) :
    M * outer v * Mᴴ = outer (M *ᵥ v) := by
  rw [outer, mul_vecMulVec, vecMulVec_mul, outer, star_mulVec]

/-! ### Corner zero -/

section Corner

variable {P : Mat (N + 1)}

theorem dot_lc (hP : P * P = P ∧ Pᴴ = P) : star (lc P) ⬝ᵥ lc P = cor P := by
  have h := congrFun (congrFun hP.1 (Fin.last N)) (Fin.last N)
  rw [Matrix.mul_apply] at h
  rw [cor, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_eq_star hP.2 (Fin.last N) i]
  rfl

theorem lc_eq_zero (hP : P * P = P ∧ Pᴴ = P) (h0 : cor P = 0) : lc P = 0 :=
  dotProduct_star_self_eq_zero.1 ((dot_lc hP).trans h0)

theorem eq_AA_tl (hP : P * P = P ∧ Pᴴ = P) (h0 : cor P = 0) : P = AA (tl P) := by
  have hl := lc_eq_zero hP h0
  have hc : ∀ i, P i (Fin.last N) = 0 := fun i => congrFun hl i
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa using hc _
  · rw [apply_eq_star hP.2, hc]; simp
  · simpa using hc _
  · simp [tl]

theorem tl_mem (h : P ∈ Grass n (N + 1)) (h0 : cor P = 0) : tl P ∈ Grass n N := by
  rw [← AA_mem_iff, ← eq_AA_tl (proj_of_mem h) h0]
  exact h

end Corner

/-! ### Corner nonzero -/

section Piv

variable {P : Mat (N + 1)}

theorem star_cor (hP : Pᴴ = P) : star (cor P) = cor P := by
  rw [cor, ← apply_eq_star hP]

theorem mulVec_lc (hP : P * P = P ∧ Pᴴ = P) : P *ᵥ lc P = lc P := by
  ext i
  have h := congrFun (congrFun hP.1 i) (Fin.last N)
  rw [Matrix.mul_apply] at h
  exact h

theorem lc_vecMul (hP : P * P = P ∧ Pᴴ = P) : star (lc P) ᵥ* P = star (lc P) := by
  have := congrArg star (mulVec_lc hP)
  rwa [star_mulVec, hP.2] at this

/-- `P - p⁻¹ w w*`. -/
def Q0 (P : Mat (N + 1)) : Mat (N + 1) := P - (cor P)⁻¹ • outer (lc P)

/-- **The projection onto `range P ∩ eₙ^⊥`**, as an `N × N` matrix. -/
def piM (P : Mat (N + 1)) : Mat N := tl (Q0 P)

theorem Q0_proj (hP : P * P = P ∧ Pᴴ = P) (h0 : cor P ≠ 0) : Q0 P * Q0 P = Q0 P ∧ (Q0 P)ᴴ = Q0 P := by
  have h1 : P * outer (lc P) = outer (lc P) := by rw [mul_outer, mulVec_lc hP]; rfl
  have h2 : outer (lc P) * P = outer (lc P) := by rw [outer_mul, lc_vecMul hP]; rfl
  have h3 : outer (lc P) * outer (lc P) = cor P • outer (lc P) := by rw [outer_mul_outer, dot_lc hP]
  refine ⟨?_, ?_⟩
  · simp only [Q0, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, h1, h2, h3, hP.1, smul_smul,
      inv_mul_cancel₀ h0, one_smul]
    abel
  · rw [Q0, conjTranspose_sub, conjTranspose_smul, outer_conjTranspose, hP.2, star_inv₀, star_cor hP.2]

theorem cor_Q0 (hP : P * P = P ∧ Pᴴ = P) (h0 : cor P ≠ 0) : cor (Q0 P) = 0 := by
  have : (outer (lc P)) (Fin.last N) (Fin.last N) = cor P * cor P := by
    change cor P * star (cor P) = cor P * cor P
    rw [star_cor hP.2]
  show (P - (cor P)⁻¹ • outer (lc P)) (Fin.last N) (Fin.last N) = 0
  rw [Matrix.sub_apply, Matrix.smul_apply, this, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h0,
    one_mul]
  exact sub_self _

theorem trace_Q0 (hP : P * P = P ∧ Pᴴ = P) (h0 : cor P ≠ 0) : (Q0 P).trace = P.trace - 1 := by
  rw [Q0, trace_sub, trace_smul, trace_outer, dot_lc hP, smul_eq_mul, inv_mul_cancel₀ h0]

theorem eq_AA_piM (hP : P * P = P ∧ Pᴴ = P) (h0 : cor P ≠ 0) :
    P = AA (piM P) + (cor P)⁻¹ • outer (lc P) := by
  rw [piM, ← eq_AA_tl (Q0_proj hP h0) (cor_Q0 hP h0), Q0, sub_add_cancel]

theorem piM_mem (h : P ∈ Grass (n + 1) (N + 1)) (h0 : cor P ≠ 0) : piM P ∈ Grass n N := by
  have hP := proj_of_mem h
  rw [← AA_mem_iff, piM, ← eq_AA_tl (Q0_proj hP h0) (cor_Q0 hP h0)]
  refine mem_grass_iff.2 ⟨(Q0_proj hP h0).1, (Q0_proj hP h0).2, ?_⟩
  rw [trace_Q0 hP h0, (mem_grass_iff.1 h).2.2]
  push_cast; ring

/-- `AA (piM P) * w = 0`. -/
theorem AA_piM_mulVec_lc (hP : P * P = P ∧ Pᴴ = P) (h0 : cor P ≠ 0) :
    AA (piM P) *ᵥ lc P = 0 := by
  have h := eq_AA_piM hP h0
  have e : AA (piM P) = P - (cor P)⁻¹ • outer (lc P) := eq_sub_of_add_eq h.symm
  rw [e, sub_mulVec, mulVec_lc hP, smul_mulVec, outer, vecMulVec_mulVec, dot_lc hP]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Pi.zero_apply]
  rw [mul_comm (lc P i), ← mul_assoc, inv_mul_cancel₀ h0, one_mul, sub_self]

/-- **`π (diag(B, 0) + v v*) = B`** when the last coordinate of `v` is a nonzero real. -/
theorem piM_AA_add_outer (B : Mat N) (v : Fin (N + 1) → ℂ) {s : ℝ} (hs : v (Fin.last N) = s)
    (hs0 : s ≠ 0) : piM (AA B + outer v) = B := by
  have hlc : lc (AA B + outer v) = (s : ℂ) • v := by
    ext i
    have h0 := congrFun (lc_AA B) i
    simp only [lc, Pi.zero_apply] at h0
    simp [lc, outer, vecMulVec_apply, hs, Complex.conj_ofReal, mul_comm, h0]
  have hcor : cor (AA B + outer v) = (s : ℂ) * s := by
    simp [cor, outer, vecMulVec_apply, hs, Complex.conj_ofReal]
  have hs' : (s : ℂ) * s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hs0) (Complex.ofReal_ne_zero.2 hs0)
  rw [piM, Q0, hlc, hcor, outer_smul, smul_smul, inv_mul_cancel₀ hs', one_smul, add_sub_cancel_right,
    tl_AA]

theorem cor_AA_add_outer (B : Mat N) (v : Fin (N + 1) → ℂ) :
    cor (AA B + outer v) = v (Fin.last N) * star (v (Fin.last N)) := by
  simp [cor, outer, vecMulVec_apply]

end Piv

/-! ### Order of projections -/

section Order

variable {P Q : Mat (N + 1)}

theorem mul_eq_of_mul_eq (hP : P * P = P ∧ Pᴴ = P) (hQ : Q * Q = Q ∧ Qᴴ = Q) (h : Q * P = P) :
    P * Q = P := by
  have := congrArg conjTranspose h
  rwa [conjTranspose_mul, hP.2, hQ.2] at this

theorem cor_eq_zero_of_le (_hP : P * P = P ∧ Pᴴ = P) (hQ : Q * Q = Q ∧ Qᴴ = Q) (h : Q * P = P)
    (hq : cor Q = 0) : cor P = 0 := by
  rw [eq_AA_tl hQ hq] at h
  rw [cor, ← h]
  simp [Matrix.mul_apply]

theorem tl_le_of_cor_zero (hP : P * P = P ∧ Pᴴ = P) (hQ : Q * Q = Q ∧ Qᴴ = Q) (h : Q * P = P)
    (hq : cor Q = 0) : tl Q * tl P = tl P := by
  have hp := cor_eq_zero_of_le hP hQ h hq
  rw [eq_AA_tl hQ hq, eq_AA_tl hP hp, AA_mul] at h
  exact AA_injective h

theorem piM_le_tl (hP : P * P = P ∧ Pᴴ = P) (hQ : Q * Q = Q ∧ Qᴴ = Q) (h : Q * P = P)
    (hq : cor Q ≠ 0) (hp : cor P = 0) : piM Q * tl P = tl P := by
  have hPQ := mul_eq_of_mul_eq hP hQ h
  have hl : P *ᵥ lc Q = 0 := by
    have : P *ᵥ lc Q = lc (P * Q) := by ext i; simp [lc, Matrix.mul_apply, mulVec, dotProduct]
    rw [this, hPQ, lc_eq_zero hP hp]
  have hm : Q0 Q * P = P := by
    have : star (lc Q) ᵥ* P = 0 := by
      have := congrArg star hl
      rwa [star_mulVec, hP.2, star_zero] at this
    rw [Q0, sub_mul, h, Matrix.smul_mul, outer_mul, this]
    have hz : vecMulVec (lc Q) (0 : Fin (N + 1) → ℂ) = 0 := by ext; simp [vecMulVec_apply]
    rw [hz, smul_zero, sub_zero]
  rw [eq_AA_tl (Q0_proj hQ hq) (cor_Q0 hQ hq), eq_AA_tl hP hp, AA_mul] at hm
  rw [piM]
  exact AA_injective hm

theorem piM_le_piM (hP : P * P = P ∧ Pᴴ = P) (hQ : Q * Q = Q ∧ Qᴴ = Q) (h : Q * P = P)
    (hq : cor Q ≠ 0) (hp : cor P ≠ 0) : piM Q * piM P = piM P := by
  have hPQ := mul_eq_of_mul_eq hP hQ h
  -- `Q w = w`, `z* P = w*`, `z* w = p` with `w = P eₙ`, `z = Q eₙ`
  have e1 : Q *ᵥ lc P = lc P := by
    have : Q *ᵥ lc P = lc (Q * P) := by ext i; simp [lc, Matrix.mul_apply, mulVec, dotProduct]
    rw [this, h]
  have e2 : star (lc Q) ᵥ* P = star (lc P) := by
    have h' : P *ᵥ lc Q = lc P := by
      have : P *ᵥ lc Q = lc (P * Q) := by ext i; simp [lc, Matrix.mul_apply, mulVec, dotProduct]
      rw [this, hPQ]
    have := congrArg star h'
    rwa [star_mulVec, hP.2] at this
  have e3 : star (lc Q) ⬝ᵥ lc P = cor P := by
    have : star (lc Q) ⬝ᵥ lc P = (star (lc Q) ᵥ* P) ⬝ᵥ lc P := by
      rw [← dotProduct_mulVec, mulVec_lc hP]
    rw [this, e2, dot_lc hP]
  have hm : Q0 Q * Q0 P = Q0 P := by
    simp only [Q0, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, h]
    rw [mul_outer Q (lc P), e1, outer_mul P (lc Q), e2]
    rw [show outer (lc Q) * outer (lc P) = vecMulVec (lc Q) ((star (lc Q) ⬝ᵥ lc P) • star (lc P)) from
      vecMulVec_mul_vecMulVec _ _ _ _, e3]
    have : vecMulVec (lc Q) (cor P • star (lc P)) = cor P • vecMulVec (lc Q) (star (lc P)) := by
      ext i j; simp [vecMulVec_apply]; ring
    have e4 : (cor P)⁻¹ * (cor Q)⁻¹ * cor P = (cor Q)⁻¹ := by field_simp
    rw [this, smul_smul, smul_smul, e4]
    unfold outer
    abel
  rw [eq_AA_tl (Q0_proj hQ hq) (cor_Q0 hQ hq), eq_AA_tl (Q0_proj hP hp) (cor_Q0 hP hp), AA_mul] at hm
  exact AA_injective hm

end Order

/-! ### The block `diag(K, 1)` -/

/-- `diag(K, 1)`. -/
def blk {m l : ℕ} (K : Matrix (Fin m) (Fin l) ℂ) : Matrix (Fin (m + 1)) (Fin (l + 1)) ℂ :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' => K i' j') j) i

section Blk

variable {m l r : ℕ}

@[simp] theorem blk_last_last (K : Matrix (Fin m) (Fin l) ℂ) : blk K (Fin.last m) (Fin.last l) = 1 := by
  simp [blk]
@[simp] theorem blk_last_castSucc (K : Matrix (Fin m) (Fin l) ℂ) (j : Fin l) :
    blk K (Fin.last m) j.castSucc = 0 := by simp [blk]
@[simp] theorem blk_castSucc_last (K : Matrix (Fin m) (Fin l) ℂ) (i : Fin m) :
    blk K i.castSucc (Fin.last l) = 0 := by simp [blk]
@[simp] theorem blk_castSucc_castSucc (K : Matrix (Fin m) (Fin l) ℂ) (i : Fin m) (j : Fin l) :
    blk K i.castSucc j.castSucc = K i j := by simp [blk]

theorem blk_conjTranspose (K : Matrix (Fin m) (Fin l) ℂ) : (blk K)ᴴ = blk Kᴴ := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem blk_mul (K : Matrix (Fin m) (Fin l) ℂ) (L : Matrix (Fin l) (Fin r) ℂ) :
    blk K * blk L = blk (K * L) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem blk_one : blk (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

theorem blk_mulVec_vsnoc (K : Matrix (Fin m) (Fin l) ℂ) (y : Fin l → ℂ) (s : ℂ) :
    blk K *ᵥ vsnoc y s = vsnoc (K *ᵥ y) s := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

theorem AA_add_blk (B M : Mat m) : AA B + blk M = blk (B + M) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem continuous_blk : Continuous (blk : Matrix (Fin m) (Fin l) ℂ → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa using (continuous_const : Continuous fun _ : Matrix (Fin m) (Fin l) ℂ => (1 : ℂ))
  · simpa using (continuous_const : Continuous fun _ : Matrix (Fin m) (Fin l) ℂ => (0 : ℂ))
  · simpa using (continuous_const : Continuous fun _ : Matrix (Fin m) (Fin l) ℂ => (0 : ℂ))
  · simpa using (continuous_id.matrix_elem i j)

end Blk

/-! ### Column reindexing -/

/-- Reindex the columns along `a = b`. -/
def castC {m a b : ℕ} (h : a = b) (K : Matrix (Fin m) (Fin a) ℂ) : Matrix (Fin m) (Fin b) ℂ :=
  K.submatrix id (Fin.cast h.symm)

theorem castC_conj_mul {m a b : ℕ} (h : a = b) (K : Matrix (Fin m) (Fin a) ℂ) :
    (castC h K)ᴴ * castC h K = 1 ↔ Kᴴ * K = 1 := by
  subst h; simp [castC]

theorem castC_mul_conj {m a b : ℕ} (h : a = b) (K : Matrix (Fin m) (Fin a) ℂ) :
    castC h K * (castC h K)ᴴ = K * Kᴴ := by
  subst h; simp [castC]

theorem continuous_castC {m a b : ℕ} (h : a = b) :
    Continuous (castC (m := m) h) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_elem _ _

/-! ### The rotation frame of `(y, s)^⊥` -/

/-- `1 - (1 + s)⁻¹ y y*`. -/
def Rtop (y : Fin k → ℂ) (s : ℝ) : Mat k := 1 - ((1 + s : ℝ) : ℂ)⁻¹ • outer y

/-- **The frame of `(y, s)^⊥`**: the first `k` columns of the rotation carrying `eₖ` to `(y, s)`. -/
def Rm (y : Fin k → ℂ) (s : ℝ) : Matrix (Fin (k + 1)) (Fin k) ℂ :=
  Matrix.of fun i j => Fin.lastCases (-star (y j)) (fun i' => Rtop y s i' j) i

theorem Rm_conj_mul (y : Fin k → ℂ) (s : ℝ) :
    (Rm y s)ᴴ * Rm y s = (Rtop y s)ᴴ * Rtop y s + outer y := by
  ext i j
  simp [Rm, Matrix.mul_apply, Fin.sum_univ_castSucc, outer, vecMulVec_apply, mul_comm]

theorem Rtop_conjTranspose (y : Fin k → ℂ) (s : ℝ) : (Rtop y s)ᴴ = Rtop y s := by
  rw [Rtop, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, outer_conjTranspose, star_inv₀,
    Complex.star_def, Complex.conj_ofReal]

theorem Rm_frame {y : Fin k → ℂ} {s : ℝ} (hs : 0 ≤ s) (hy : star y ⬝ᵥ y = ((1 - s ^ 2 : ℝ) : ℂ)) :
    (Rm y s)ᴴ * Rm y s = 1 := by
  rw [Rm_conj_mul, Rtop_conjTranspose]
  have h1 : (1 + s : ℝ) ≠ 0 := by linarith
  have h1' : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  simp only [Rtop, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    outer_mul_outer, hy, smul_smul]
  have key : (1 : ℂ) - ((1 + s : ℝ) : ℂ)⁻¹ - ((1 + s : ℝ) : ℂ)⁻¹ +
      ((1 + s : ℝ) : ℂ)⁻¹ * (((1 + s : ℝ) : ℂ)⁻¹ * ((1 - s ^ 2 : ℝ) : ℂ)) = 0 := by
    field_simp
    push_cast
    ring
  have : (1 : Mat k) - ((1 + s : ℝ) : ℂ)⁻¹ • outer y - (((1 + s : ℝ) : ℂ)⁻¹ • outer y -
      (((1 + s : ℝ) : ℂ)⁻¹ * (((1 + s : ℝ) : ℂ)⁻¹ * ((1 - s ^ 2 : ℝ) : ℂ))) • outer y) + outer y =
      1 + ((1 : ℂ) - ((1 + s : ℝ) : ℂ)⁻¹ - ((1 + s : ℝ) : ℂ)⁻¹ +
        ((1 + s : ℝ) : ℂ)⁻¹ * (((1 + s : ℝ) : ℂ)⁻¹ * ((1 - s ^ 2 : ℝ) : ℂ))) • outer y := by
    simp only [sub_smul, add_smul, one_smul]; abel
  rw [this, key, zero_smul, add_zero]

theorem star_Rtop (y : Fin k → ℂ) (s : ℝ) (i j : Fin k) :
    (starRingEnd ℂ) (Rtop y s i j) = Rtop y s j i := by
  have := congrFun (congrFun (Rtop_conjTranspose y s) j) i
  rw [conjTranspose_apply] at this
  exact this

theorem Rm_conj_mulVec {y : Fin k → ℂ} {s : ℝ} (hs : 0 ≤ s) (hy : star y ⬝ᵥ y = ((1 - s ^ 2 : ℝ) : ℂ)) :
    (Rm y s)ᴴ *ᵥ vsnoc y s = 0 := by
  have h1 : (1 + s : ℝ) ≠ 0 := by linarith
  have e : (Rm y s)ᴴ *ᵥ vsnoc y s = Rtop y s *ᵥ y - (s : ℂ) • y := by
    ext j
    simp [Rm, mulVec, dotProduct, Fin.sum_univ_castSucc, conjTranspose_apply, star_Rtop, mul_comm,
      sub_eq_add_neg]
  rw [e, Rtop, sub_mulVec, one_mulVec, smul_mulVec, outer, vecMulVec_mulVec, hy]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  have h1' : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  field_simp
  push_cast
  ring

/-- The square matrix `[Rm y s | (y, s)]`. -/
def Usq (y : Fin k → ℂ) (s : ℝ) : Mat (k + 1) :=
  Matrix.of fun i j => Fin.lastCases (vsnoc y s i) (fun j' => Rm y s i j') j

theorem Usq_conj_mul {y : Fin k → ℂ} {s : ℝ} (hs : 0 ≤ s) (hy : star y ⬝ᵥ y = ((1 - s ^ 2 : ℝ) : ℂ)) :
    (Usq y s)ᴴ * Usq y s = 1 := by
  have hR := Rm_frame hs hy
  have hz := Rm_conj_mulVec hs hy
  have hzz : star (vsnoc y (s : ℂ)) ⬝ᵥ vsnoc y s = 1 := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Pi.star_apply, vsnoc_castSucc, vsnoc_last]
    rw [show (∑ i : Fin k, star (y i) * y i) = star y ⬝ᵥ y from rfl, hy, Complex.star_def,
      Complex.conj_ofReal]
    push_cast; ring
  have hne : ∀ j : Fin k, Fin.last k ≠ j.castSucc := fun j => (Fin.castSucc_ne_last j).symm
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa [Usq, Matrix.mul_apply, Matrix.one_apply, dotProduct] using hzz
  · have := congrFun hz j
    have e : ((Rm y s)ᴴ *ᵥ vsnoc y s) j = ∑ x, star (Rm y s x j) * vsnoc y s x := by
      simp [mulVec, dotProduct, conjTranspose_apply]
    have hc : ∑ x, star (Rm y s x j) * vsnoc y s x = 0 := e.symm.trans this
    have := congrArg star hc
    simp only [star_sum, star_mul', star_star, star_zero] at this
    simpa [Usq, Matrix.mul_apply, Matrix.one_apply, hne, mul_comm] using this
  · have := congrFun hz i
    simpa [Usq, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_ne_last, mulVec, dotProduct,
      conjTranspose_apply] using this
  · have := congrFun (congrFun hR i) j
    simpa [Usq, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply] using this

theorem Rm_mul_conj {y : Fin k → ℂ} {s : ℝ} (hs : 0 ≤ s) (hy : star y ⬝ᵥ y = ((1 - s ^ 2 : ℝ) : ℂ)) :
    Rm y s * (Rm y s)ᴴ = 1 - outer (vsnoc y s) := by
  have hU : Usq y s * (Usq y s)ᴴ = 1 := mul_eq_one_comm.1 (Usq_conj_mul hs hy)
  have e : Usq y s * (Usq y s)ᴴ = Rm y s * (Rm y s)ᴴ + outer (vsnoc y s) := by
    ext i j
    simp [Usq, Matrix.mul_apply, Fin.sum_univ_castSucc, outer, vecMulVec_apply, conjTranspose_apply,
      add_comm]
  rw [e] at hU
  exact eq_sub_of_add_eq hU

end StableAdams.SectionedFibrationClassification.Schubert
