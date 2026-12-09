module

public import StableAdams.Topology.Grassmannian.DirectSum.RightUnit
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The left unit, odd-embedding rotations, and the associativity re-embedding on `G∞(k)`

* **`unitL k`** (`P ↦ 0 ⊕ P`), `unitL_eq : unitL = swapG ∘ unitR`, and **`unitLHomotopy k : id ≃ unitL`** (the right-unit
  homotopy followed by the swap rotation);
* **`OddEmb`**: an injective coordinate map `g : ℕ → ℕ` with odd values, an explicit inverse on its (decidable)
  range and a stage bound `S`;
* for `E : OddEmb`, the isometry path `V_t e_a = cos(πt/2) e_{2a} + sin(πt/2) e_{g a}` (`oddMat_isometry`), the
  stage maps `oddGrass`, the padded formula `oddFun`, and **`oddRotHomotopy E k : unitR k ≃ gConj E k`** from
  `P ↦ P ⊕ 0` to conjugation by `g` (`gConj`, `gConj_val`);
* **`assocEmb`**: the odd embedding with `g·((A ⊕ B) ⊕ C) = 0 ⊕ (A ⊕ (B ⊕ C))` on padded functions
  (`oddConjFun_assoc`), whence on points **`gConj_assoc`**:
  `gConj assocEmb ((P ⊕ Q) ⊕ R) = 0 ⊕ (P ⊕ (Q ⊕ R))` after the rank relabellings.

So `(P ⊕ Q) ⊕ R` and `P ⊕ (Q ⊕ R)` are joined by the explicit chain of homotopies
`unitRHomotopy`, `oddRotHomotopy assocEmb` and `unitLHomotopy`.
-/

noncomputable section

open Matrix Topology Function Real CategoryTheory MonoidalCategory Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The left unit -/

/-- **The left-unit map** `P ↦ 0 ⊕ P` (after the rank relabelling `0 + k = k`). -/
def unitLfun (k : ℕ) (P : Ginf k) : Ginf k := reGfun (Nat.zero_add k) (sumGinf zeroG P)

theorem unitLfun_eq (k : ℕ) (P : Ginf k) : unitLfun k P = swapGC k (unitR k P) :=
  Subtype.ext (sumGinf_comm P zeroG)

/-- The left-unit map as a continuous map. -/
def unitL (k : ℕ) : C(Ginf k, Ginf k) :=
  ⟨unitLfun k, ((swapGC k).comp (unitR k)).continuous.congr fun P => (unitLfun_eq k P).symm⟩

theorem unitL_eq (k : ℕ) : unitL k = (swapGC k).comp (unitR k) := ContinuousMap.ext (unitLfun_eq k)

/-- **The left-unit homotopy** `id ≃ (P ↦ 0 ⊕ P)`. -/
def unitLHomotopy (k : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (Ginf k)) (unitL k) :=
  (unitRHomotopy k).trans
    (((rotHomotopy k).compContinuousMap (unitR k)).cast (ContinuousMap.id_comp _) (unitL_eq k).symm)

/-! ### Odd embeddings -/

/-- An injective coordinate map with odd values, an explicit inverse on its decidable range, and a stage bound. -/
structure OddEmb where
  g : ℕ → ℕ
  ginv : ℕ → ℕ
  R : ℕ → Bool
  hR : ∀ i, R i = true ↔ ∃ a, g a = i
  hinv : ∀ a, ginv (g a) = a
  hodd : ∀ a, g a % 2 = 1
  S : ℕ → ℕ
  hS : ∀ N a, a < N → g a < S N
  hS2 : ∀ N, N + N ≤ S N

namespace OddEmb

variable (E : OddEmb)

theorem g_inj {a b : ℕ} (h : E.g a = E.g b) : a = b := by rw [← E.hinv a, h, E.hinv]

theorem g_ginv {i : ℕ} (h : E.R i = true) : E.g (E.ginv i) = i := by
  obtain ⟨a, rfl⟩ := (E.hR i).1 h; rw [E.hinv]

theorem two_lt {N : ℕ} (a : Fin N) : 2 * a.1 < E.S N := by have := E.hS2 N; have := a.2; omega
theorem g_lt {N : ℕ} (a : Fin N) : E.g a.1 < E.S N := E.hS N a.1 a.2

end OddEmb

variable (E : OddEmb)

/-- `sin (π t / 2)` (real). -/
def sRe (t : ℝ) : ℂ := (Real.sin (π * t / 2) : ℂ)

theorem star_sRe (t : ℝ) : star (sRe t) = sRe t := Complex.conj_ofReal _

theorem cR_sq_add_sRe (t : ℝ) : cR t * cR t + sRe t * sRe t = 1 := by
  simp only [cR, sRe]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  simp

theorem continuous_sRe : Continuous sRe :=
  Complex.continuous_ofReal.comp (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))

/-- The isometry `V_t` on stage `N`, an `S N × N` matrix. -/
def oddMat (t : ℝ) (N : ℕ) : Matrix (Fin (E.S N)) (Fin N) ℂ := fun i a =>
  (if i.1 = 2 * a.1 then cR t else 0) + (if i.1 = E.g a.1 then sRe t else 0)

theorem star_oddMat (t : ℝ) {N : ℕ} (i : Fin (E.S N)) (a : Fin N) : star (oddMat E t N i a) = oddMat E t N i a := by
  unfold oddMat; rw [star_add]; congr 1 <;> split_ifs <;> simp [star_cR, star_sRe]

theorem sum_oddMat_mul (t : ℝ) {N : ℕ} (a : Fin N) (h : Fin (E.S N) → ℂ) :
    ∑ i, oddMat E t N i a * h i = cR t * h ⟨2 * a.1, E.two_lt a⟩ + sRe t * h ⟨E.g a.1, E.g_lt a⟩ := by
  simp only [oddMat, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [sum_val_eq (2 * a.1) (E.two_lt a) (fun i => cR t * h i), sum_val_eq (E.g a.1) (E.g_lt a) (fun i => sRe t * h i)]

/-- **`V_t` is an isometry.** -/
theorem oddMat_isometry (t : ℝ) {N : ℕ} : (oddMat E t N)ᴴ * oddMat E t N = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  have e : ∀ i, (oddMat E t N)ᴴ a i * oddMat E t N i b = oddMat E t N i a * oddMat E t N i b := fun i => by
    rw [conjTranspose_apply, star_oddMat]
  simp only [e]
  rw [sum_oddMat_mul, Matrix.one_apply]
  simp only [oddMat]
  have p1 : ¬ (2 * a.1 = E.g b.1) := by have := E.hodd b.1; omega
  have p2 : ¬ (E.g a.1 = 2 * b.1) := by have := E.hodd a.1; omega
  rw [ite_eq_right p1, ite_eq_right p2, add_zero, zero_add]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; exact cR_sq_add_sRe t
  · have q1 : ¬ (2 * a.1 = 2 * b.1) := fun h => hab (Fin.ext (by omega))
    have q2 : ¬ (E.g a.1 = E.g b.1) := fun h => hab (Fin.ext (E.g_inj h))
    rw [ite_eq_right q1, ite_eq_right q2, ite_eq_right hab]; ring

theorem continuous_oddMat (N : ℕ) : Continuous fun t : ℝ => oddMat E t N := by
  refine continuous_pi fun i => continuous_pi fun a => ?_
  unfold oddMat
  refine Continuous.add ?_ ?_ <;> split_ifs
  · exact continuous_cR
  · exact continuous_const
  · exact continuous_sRe
  · exact continuous_const

theorem oddGrass_mem {k N : ℕ} (t : ℝ) (P : Grass k N) :
    oddMat E t N * P.1 * (oddMat E t N)ᴴ ∈ Grass k (E.S N) := by
  set U := oddMat E t N
  have hu : Uᴴ * U = 1 := oddMat_isometry E t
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

/-- Conjugation of a stage-`N` projection by `V_t`, landing in stage `S N`. -/
def oddGrass {k N : ℕ} (t : ℝ) (P : Grass k N) : Grass k (E.S N) := ⟨_, oddGrass_mem E t P⟩

/-- Weight of the even slot. -/
def oddW1 (t : ℝ) (i : ℕ) : ℂ := if i % 2 = 0 then cR t else 0

/-- Weight of the `g`-slot. -/
def oddW2 (t : ℝ) (i : ℕ) : ℂ := if E.R i = true then sRe t else 0

/-- **The padded formula** of conjugation by `V_t`. -/
def oddFun (t : ℝ) (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  oddW1 t i * (oddW1 t j * A (i / 2) (j / 2) + oddW2 E t j * A (i / 2) (E.ginv j)) +
    oddW2 E t i * (oddW1 t j * A (E.ginv i) (j / 2) + oddW2 E t j * A (E.ginv i) (E.ginv j))

theorem sum_row_oddMat (t : ℝ) {N : ℕ} (i : Fin (E.S N)) (f : Fin N → ℂ) (fp : ℕ → ℂ)
    (hf : ∀ a : Fin N, fp a.1 = f a) (hz : ∀ a, N ≤ a → fp a = 0) :
    ∑ a, oddMat E t N i a * f a = oddW1 t i.1 * fp (i.1 / 2) + oddW2 E t i.1 * fp (E.ginv i.1) := by
  simp only [oddMat, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases he : i.1 % 2 = 0 ∧ i.1 / 2 < N
    · rw [Finset.sum_eq_single ⟨i.1 / 2, he.2⟩]
      · rw [ite_eq_left (by simp only; omega), oddW1, ite_eq_left he.1, ← hf]
      · intro a _ ha; rw [ite_eq_right]; intro h; exact ha (Fin.ext (by simp only; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz' : oddW1 t i.1 * fp (i.1 / 2) = 0 := by
        rcases not_and_or.1 he with h | h
        · rw [oddW1, ite_eq_right h, zero_mul]
        · rw [hz _ (not_lt.1 h), mul_zero]
      rw [hz']
      exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => he ⟨by omega, by have := a.2; omega⟩
  · by_cases hR : E.R i.1 = true
    · by_cases hN : E.ginv i.1 < N
      · rw [Finset.sum_eq_single ⟨E.ginv i.1, hN⟩]
        · rw [ite_eq_left (E.g_ginv hR).symm, oddW2, ite_eq_left hR, ← hf]
        · intro a _ ha; rw [ite_eq_right]; intro h
          exact ha (Fin.ext (by show a.1 = E.ginv i.1; rw [h, E.hinv]))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hz _ (not_lt.1 hN), mul_zero]
        refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hN ?_
        rw [h, E.hinv]; exact a.2
    · rw [oddW2, ite_eq_right hR, zero_mul]
      exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hR ((E.hR _).2 ⟨a.1, h.symm⟩)

theorem padG_oddGrass {k N : ℕ} (t : ℝ) (P : Grass k N) :
    padG k (E.S N) (oddGrass E t P) = oddFun E t (padG k N P) := by
  funext i j
  have hz : ∀ (r : ℕ) (a : ℕ), N ≤ a → padG k N P a r = 0 := fun r a ha => by simp [padG, not_lt.2 ha]
  have hz' : ∀ (r : ℕ) (a : ℕ), N ≤ a → padG k N P r a = 0 := fun r a ha => by
    unfold padG; split_ifs <;> first | rfl | omega
  have hout : ∀ i, E.S N ≤ i → N ≤ i / 2 ∧ (E.R i = true → N ≤ E.ginv i) := fun i hi => by
    refine ⟨by have := E.hS2 N; omega, fun hR => ?_⟩
    by_contra hc; push_neg at hc
    have := E.hS N _ hc; rw [E.g_ginv hR] at this; omega
  by_cases hi : i < E.S N
  · by_cases hj : j < E.S N
    · have hl : padG k (E.S N) (oddGrass E t P) i j =
          (oddMat E t N * P.1 * (oddMat E t N)ᴴ) ⟨i, hi⟩ ⟨j, hj⟩ := by
        simp only [padG, hi, hj, ↓reduceDIte]; rfl
      rw [hl, Matrix.mul_apply]
      have hcol : ∀ a : Fin N, (oddMat E t N * P.1) ⟨i, hi⟩ a =
          oddW1 t i * padG k N P (i / 2) a.1 + oddW2 E t i * padG k N P (E.ginv i) a.1 := fun a => by
        rw [Matrix.mul_apply]
        exact sum_row_oddMat E t ⟨i, hi⟩ (fun b => P.1 b a) (fun r => padG k N P r a.1)
          (fun b => by simp [padG, b.2, a.2]) (fun r hr => hz _ r hr)
      have e : ∀ a : Fin N, (oddMat E t N * P.1) ⟨i, hi⟩ a * (oddMat E t N)ᴴ a ⟨j, hj⟩ =
          oddMat E t N ⟨j, hj⟩ a *
            (oddW1 t i * padG k N P (i / 2) a.1 + oddW2 E t i * padG k N P (E.ginv i) a.1) := fun a => by
        rw [hcol, conjTranspose_apply, mul_comm, star_oddMat]
      simp only [e]
      rw [sum_row_oddMat E t ⟨j, hj⟩ _
        (fun r => oddW1 t i * padG k N P (i / 2) r + oddW2 E t i * padG k N P (E.ginv i) r)
        (fun _ => rfl) (fun r hr => by rw [hz' _ r hr, hz' _ r hr]; ring)]
      simp only [oddFun]
      ring
    · obtain ⟨h1, h2⟩ := hout j (not_lt.1 hj)
      have e2 : oddW2 E t j * padG k N P (i / 2) (E.ginv j) = 0 ∧
          oddW2 E t j * padG k N P (E.ginv i) (E.ginv j) = 0 := by
        by_cases hR : E.R j = true
        · rw [hz' _ _ (h2 hR), hz' _ _ (h2 hR)]; simp
        · simp [oddW2, hR]
      simp only [padG, hi, hj, ↓reduceDIte, oddFun]
      have h1' := hz' (i / 2) (j / 2) h1
      have h1'' := hz' (E.ginv i) (j / 2) h1
      simp only [padG] at h1' h1'' e2
      rw [h1', h1'', e2.1, e2.2]; ring
  · obtain ⟨h1, h2⟩ := hout i (not_lt.1 hi)
    have e2 : ∀ r, oddW2 E t i * padG k N P (E.ginv i) r = 0 := fun r => by
      by_cases hR : E.R i = true
      · rw [hz _ _ (h2 hR)]; simp
      · simp [oddW2, hR]
    have h1' : ∀ r, padG k N P (i / 2) r = 0 := fun r => hz r _ h1
    have lhs : padG k (E.S N) (oddGrass E t P) i j = 0 := by simp [padG, hi]
    rw [lhs]
    simp only [oddFun]
    rw [h1', h1']
    have f1 := e2 (j / 2)
    have f2 := e2 (E.ginv j)
    linear_combination (-oddW1 t j) * f1 + (-oddW2 E t j) * f2

theorem continuous_oddGrass {k N : ℕ} : Continuous fun p : ℝ × Grass k N => oddGrass E p.1 p.2 :=
  Continuous.subtype_mk ((((continuous_oddMat E N).comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).matrix_mul
    ((continuous_oddMat E N).comp continuous_fst).matrix_conjTranspose) _

/-! ### The rotation on `G∞(k)` -/

/-- **Conjugation by `V_t` on `G∞(k)`.** -/
def oddG {k : ℕ} (t : ℝ) (P : Ginf k) : Ginf k :=
  ⟨oddFun E t P.1, by
    obtain ⟨N, P', h⟩ := P.2
    exact ⟨E.S N, oddGrass E t P', by rw [padG_oddGrass, h]⟩⟩

theorem oddG_stg {k N : ℕ} (t : ℝ) (P : Grass k N) : oddG E t (stgG k N P) = stgG k (E.S N) (oddGrass E t P) :=
  Subtype.ext (padG_oddGrass E t P).symm

theorem continuous_oddG {k : ℕ} : Continuous fun p : unitInterval × Ginf k => oddG E (p.1 : ℝ) p.2 :=
  Union.continuous_of_stg_prod _ fun N => by
    have : (fun p : unitInterval × Grass k N => oddG E (p.1 : ℝ) (stgG k N p.2)) =
        stgG k (E.S N) ∘ (fun p : ℝ × Grass k N => oddGrass E p.1 p.2) ∘
          fun p : unitInterval × Grass k N => ((p.1 : ℝ), p.2) :=
      funext fun p => oddG_stg E _ _
    rw [this]
    exact (Union.continuous_stg _ _).comp ((continuous_oddGrass E).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

/-- Conjugation by the odd embedding `g` on padded functions. -/
def oddConjFun (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  if E.R i = true ∧ E.R j = true then A (E.ginv i) (E.ginv j) else 0

theorem oddFun_zero (A : ℕ → ℕ → ℂ) (i j : ℕ) : oddFun E 0 A i j = ilGfun A (fun _ _ => 0) i j := by
  have hc : cR 0 = 1 := by simp [cR]
  have hs : sRe 0 = 0 := by simp [sRe]
  simp only [oddFun, oddW1, oddW2, hc, hs, ilGfun]
  by_cases h2 : i % 2 = 0 <;> by_cases h3 : j % 2 = 0 <;> simp [h2, h3]

theorem oddFun_one (A : ℕ → ℕ → ℂ) (i j : ℕ) : oddFun E 1 A i j = oddConjFun E A i j := by
  have hc : cR 1 = 0 := by simp [cR, Real.cos_pi_div_two]
  have hs : sRe 1 = 1 := by simp [sRe, Real.sin_pi_div_two]
  simp only [oddFun, oddW1, oddW2, hc, hs, oddConjFun]
  by_cases h2 : E.R i = true <;> by_cases h3 : E.R j = true <;> simp [h2, h3]

theorem oddG_zero {k : ℕ} (P : Ginf k) : oddG E 0 P = unitR k P :=
  Subtype.ext (funext fun i => funext fun j => oddFun_zero E P.1 i j)

/-- **Conjugation by the odd embedding** on `G∞(k)`, as a continuous map (`oddG` at time one). -/
def gConj (k : ℕ) : C(Ginf k, Ginf k) :=
  ⟨oddG E 1, ((continuous_oddG E (k := k)).comp (f := fun P : Ginf k => ((1 : unitInterval), P))
    ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).congr fun P => by
      show oddG E ((1 : unitInterval) : ℝ) P = oddG E 1 P
      rw [Set.Icc.coe_one]⟩

theorem gConj_val {k : ℕ} (P : Ginf k) : (gConj E k P).1 = oddConjFun E P.1 :=
  funext fun i => funext fun j => oddFun_one E P.1 i j

/-- **The odd rotation homotopy** `(P ↦ P ⊕ 0) ≃ gConj`. -/
def oddRotHomotopy (k : ℕ) : ContinuousMap.Homotopy (unitR k) (gConj E k) where
  toFun p := oddG E (p.1 : ℝ) p.2
  continuous_toFun := continuous_oddG E
  map_zero_left P := by
    show oddG E ((0 : unitInterval) : ℝ) P = _
    rw [Set.Icc.coe_zero]; exact oddG_zero E P
  map_one_left P := by
    show oddG E ((1 : unitInterval) : ℝ) P = oddG E 1 P
    rw [Set.Icc.coe_one]

/-! ### The associativity re-embedding -/

/-- The coordinate map: `4b ↦ 4b+1`, `4b+2 ↦ 8b+3`, `2b+1 ↦ 8b+7`. -/
def assocG (a : ℕ) : ℕ := if a % 2 = 1 then 4 * a + 3 else if a % 4 = 0 then a + 1 else 2 * a - 1

/-- Its inverse on the odd numbers. -/
def assocGinv (i : ℕ) : ℕ := if i % 4 = 1 then i - 1 else if i % 8 = 3 then (i + 1) / 2 else (i - 3) / 4

/-- **The associativity odd embedding.** -/
def assocEmb : OddEmb where
  g := assocG
  ginv := assocGinv
  R i := decide (i % 2 = 1)
  hR i := by
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨assocGinv i, ?_⟩
      unfold assocG assocGinv; split_ifs <;> omega
    · rintro ⟨a, rfl⟩; unfold assocG; split_ifs <;> omega
  hinv a := by unfold assocG assocGinv; split_ifs <;> omega
  hodd a := by unfold assocG; split_ifs <;> omega
  S N := 4 * N + 4
  hS N a h := by unfold assocG; split_ifs <;> omega
  hS2 N := by omega

/-- **The associativity re-embedding on padded functions**: `g·((A ⊕ B) ⊕ C) = 0 ⊕ (A ⊕ (B ⊕ C))`. -/
theorem oddConjFun_assoc (A B C : ℕ → ℕ → ℂ) (i j : ℕ) :
    oddConjFun assocEmb (ilGfun (ilGfun A B) C) i j = ilGfun (fun _ _ => 0) (ilGfun A (ilGfun B C)) i j := by
  simp only [oddConjFun, assocEmb, decide_eq_true_eq, ilGfun, assocGinv]
  have hi : i % 2 = 0 ∨ i % 4 = 1 ∨ i % 8 = 3 ∨ i % 8 = 7 := by omega
  have hj : j % 2 = 0 ∨ j % 4 = 1 ∨ j % 8 = 3 ∨ j % 8 = 7 := by omega
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right] <;>
    first | rfl | (congr 1 <;> omega)

/-- **The associativity re-embedding on points**: `gConj ((P ⊕ Q) ⊕ R) = 0 ⊕ (P ⊕ (Q ⊕ R))`, after the rank
relabellings `(a + b) + c = a + (b + c)`. -/
theorem gConj_assoc {a b c : ℕ} (P : Ginf a) (Q : Ginf b) (R : Ginf c) :
    gConj assocEmb (a + b + c) (sumGinf (sumGinf P Q) R) =
      unitLfun (a + b + c) (reGfun (Nat.add_assoc a b c).symm (sumGinf P (sumGinf Q R))) := by
  apply Subtype.ext
  rw [gConj_val]
  funext i j
  exact oddConjFun_assoc P.1 Q.1 R.1 i j

end StableAdams.ConnectiveComplexKTheory.KGeom
