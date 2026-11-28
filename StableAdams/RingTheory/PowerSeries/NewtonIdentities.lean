module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Newton's identities and the Adams power sums of a λ-sequence

For a commutative ring `R` and a sequence `e : ℕ → R` (the exterior powers `λᵏ x`, with `e 0 = 1`):

* `negSer e = ∑ (-1)ᵏ eₖ tᵏ` (the series `λ_{-t}`), `psiSer e = -t (d/dt) λ_{-t} · λ_{-t}⁻¹`;
* **`psiSer_mul`**: the generating form of Newton's identities, `psiSer e · λ_{-t} = -t (d/dt) λ_{-t}`;
* `psiSer_unique`: `psiSer e` is the unique series `P` with `P · λ_{-t} = -t (d/dt) λ_{-t}`; the
  coefficients are `psi e q`, with `psi e 0 = 0` (`psi_zero`);
* **`psi_cauchy`**: additivity, `psi (e * e') = psi e + psi e'` for the Cauchy product (the Cartan law of `λ_t`);
* **`psi_line`**: `psi (1, L, 0, …) q = Lᵠ` for `q ≥ 1`.
-/

noncomputable section

open PowerSeries Finset

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Newton

variable {R : Type*} [CommRing R]

/-- The series `λ_{-t} = ∑ (-1)ᵏ eₖ tᵏ`. -/
def negSer (e : ℕ → R) : R⟦X⟧ := mk fun k => (-1) ^ k * e k

/-- The right-hand side `-t (d/dt) λ_{-t}` of Newton's identities. -/
def newtonRHS (e : ℕ → R) : R⟦X⟧ := -(X * d⁄dX (negSer e))

/-- **The generating series of the Adams power sums.** -/
def psiSer (e : ℕ → R) : R⟦X⟧ := newtonRHS e * invOfUnit (negSer e) 1

/-- **The `q`-th Adams power sum of a λ-sequence.** -/
def psi (e : ℕ → R) (q : ℕ) : R := coeff q (psiSer e)

theorem constantCoeff_negSer (e : ℕ → R) : constantCoeff (negSer e) = e 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, negSer, coeff_mk, pow_zero, one_mul]

/-- **Newton's identities in generating form.** -/
theorem psiSer_mul (e : ℕ → R) (h : e 0 = 1) : psiSer e * negSer e = newtonRHS e := by
  rw [psiSer, mul_assoc, invOfUnit_mul _ _ (by rw [constantCoeff_negSer, h]; simp), mul_one]

/-- Cancellation against `λ_{-t}`. -/
theorem eq_of_mul_negSer (e : ℕ → R) (h : e 0 = 1) {P Q : R⟦X⟧} (hPQ : P * negSer e = Q * negSer e) : P = Q := by
  have hu : negSer e * invOfUnit (negSer e) 1 = 1 := mul_invOfUnit _ _ (by rw [constantCoeff_negSer, h]; simp)
  calc P = P * negSer e * invOfUnit (negSer e) 1 := by rw [mul_assoc, hu, mul_one]
    _ = Q * negSer e * invOfUnit (negSer e) 1 := by rw [hPQ]
    _ = Q := by rw [mul_assoc, hu, mul_one]

/-- The unique solution of Newton's identities. -/
theorem psiSer_unique (e : ℕ → R) (h : e 0 = 1) {P : R⟦X⟧} (hP : P * negSer e = newtonRHS e) : P = psiSer e :=
  eq_of_mul_negSer e h (hP.trans (psiSer_mul e h).symm)

theorem psi_zero (e : ℕ → R) : psi e 0 = 0 := by
  rw [psi, coeff_zero_eq_constantCoeff_apply, psiSer, map_mul, newtonRHS, map_neg, map_mul, constantCoeff_X,
    zero_mul, neg_zero, zero_mul]

/-! ### Additivity -/

/-- The Cauchy product of two sequences. -/
def cauchy (e e' : ℕ → R) (k : ℕ) : R := ∑ p ∈ antidiagonal k, e p.1 * e' p.2

theorem negSer_cauchy (e e' : ℕ → R) : negSer (cauchy e e') = negSer e * negSer e' := by
  ext k
  rw [negSer, coeff_mk, coeff_mul, cauchy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [negSer, negSer, coeff_mk, coeff_mk, ← Finset.mem_antidiagonal.1 hp, pow_add]
  ring

theorem cauchy_zero (e e' : ℕ → R) : cauchy e e' 0 = e 0 * e' 0 := by simp [cauchy]

theorem newtonRHS_cauchy (e e' : ℕ → R) :
    newtonRHS (cauchy e e') = newtonRHS e * negSer e' + newtonRHS e' * negSer e := by
  rw [newtonRHS, negSer_cauchy, Derivation.leibniz, newtonRHS, newtonRHS]
  simp only [smul_eq_mul]
  ring

/-- **The Adams power sums are additive for the Cauchy product.** -/
theorem psi_cauchy (e e' : ℕ → R) (h : e 0 = 1) (h' : e' 0 = 1) (q : ℕ) :
    psi (cauchy e e') q = psi e q + psi e' q := by
  have h'' : cauchy e e' 0 = 1 := by rw [cauchy_zero, h, h', one_mul]
  have hP : (psiSer e + psiSer e') * negSer (cauchy e e') = newtonRHS (cauchy e e') := by
    rw [negSer_cauchy, newtonRHS_cauchy, ← psiSer_mul e h, ← psiSer_mul e' h']
    ring
  rw [psi, ← psiSer_unique _ h'' hP, map_add]
  rfl

/-! ### Lines -/

/-- The λ-sequence `(1, L, 0, 0, …)` of a line. -/
def lineE (L : R) (k : ℕ) : R := if k = 0 then 1 else if k = 1 then L else 0

theorem negSer_lineE (L : R) : negSer (lineE L) = 1 - C L * X := by
  ext k
  rw [negSer, coeff_mk, map_sub, coeff_one, coeff_C_mul, coeff_X]
  rcases k with _ | _ | k <;> simp [lineE]

theorem newtonRHS_lineE (L : R) : newtonRHS (lineE L) = C L * X := by
  rw [newtonRHS, negSer_lineE, map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, zero_sub]
  ring

/-- **The Adams power sums of a line are its powers.** -/
theorem psi_line (L : R) (q : ℕ) (hq : 1 ≤ q) : psi (lineE L) q = L ^ q := by
  let Q : R⟦X⟧ := mk fun q => if q = 0 then 0 else L ^ q
  have hQ : Q * negSer (lineE L) = newtonRHS (lineE L) := by
    rw [negSer_lineE, newtonRHS_lineE, show Q * (1 - C L * X) = Q - C L * (Q * X) by ring]
    ext n
    rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_X]
    rcases n with _ | n
    · simp [Q]
    · rw [coeff_succ_mul_X]
      rcases n with _ | n
      · simp [Q]
      · simp [Q, pow_succ]; ring
  have hl : lineE L 0 = 1 := rfl
  rw [psi, ← psiSer_unique _ hl hQ]
  simp [Q, show q ≠ 0 by omega]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Newton
