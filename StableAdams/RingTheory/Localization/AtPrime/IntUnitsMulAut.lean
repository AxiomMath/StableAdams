module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PrimeUnit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.FractureSquare.AbelianGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-! A local-unit coordinate is determined by its values on primes. -/

open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ArithmeticFracture

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime]

local notation "R" => PLocal.R p

private theorem fixed_neg_one (e : Rˣ ≃* Rˣ) : e (-1) = -1 := by
  have hs : e (-1) ^ 2 = (1 : Rˣ) ^ 2 := by
    rw [← map_pow]
    simp [pow_two]
  rcases Units.eq_or_eq_neg_of_sq_eq_sq _ _ hs with he | he
  · have h : (-1 : Rˣ) = 1 := e.injective (he.trans (map_one e).symm)
    have hr := congrArg (fun v : Rˣ => toRat p (v : R)) h
    norm_num at hr
  · exact he

private theorem prime_not_unit : ¬ IsUnit ((p : ℕ) : R) := by
  rw [← map_natCast (algebraMap ℤ R), IsLocalization.AtPrime.isUnit_to_map_iff R (PLocal.P p)]
  intro h
  exact (primeCompl_iff p _).1 h dvd_rfl

private theorem fixed_nat_unit (e : Rˣ ≃* Rˣ)
    (hPrimes : ∀ (q : ℕ) [Fact q.Prime] (hpq : p ≠ q), e (primeLocalUnit p q hpq) = primeLocalUnit p q hpq)
    (n : ℕ) : ∀ (u : Rˣ), (u : R) = n → e u = u := by
  induction n using Nat.recOnMul with
  | zero =>
    intro u hu
    exact (u.ne_zero (hu.trans Nat.cast_zero)).elim
  | one =>
    intro u hu
    have h : u = 1 := Units.ext (hu.trans Nat.cast_one)
    rw [h, map_one]
  | prime q hq =>
    let : Fact q.Prime := ⟨hq⟩
    intro u hu
    have hpq : p ≠ q := by
      intro h
      subst q
      exact prime_not_unit p ⟨u, hu⟩
    have hu' : u = primeLocalUnit p q hpq := Units.ext (hu.trans (primeLocalUnit_coe q hpq).symm)
    rw [hu']
    exact hPrimes q hpq
  | mul m n hm hn =>
    intro u hu
    have huv : IsUnit ((m : R) * (n : R)) := ⟨u, hu.trans (Nat.cast_mul m n)⟩
    obtain ⟨v, hv⟩ := isUnit_of_dvd_unit (dvd_mul_right (m : R) (n : R)) huv
    obtain ⟨w, hw⟩ := isUnit_of_dvd_unit (dvd_mul_left (n : R) (m : R)) huv
    have he : v * w = u := Units.ext ((congrArg₂ (· * ·) hv hw).trans
      ((Nat.cast_mul m n).symm.trans hu.symm))
    rw [← he, map_mul, hm v hv, hn w hw]

private theorem fixed_int_unit (e : Rˣ ≃* Rˣ)
    (hPrimes : ∀ (q : ℕ) [Fact q.Prime] (hpq : p ≠ q), e (primeLocalUnit p q hpq) = primeLocalUnit p q hpq)
    (n : ℤ) (u : Rˣ) (hu : (u : R) = n) : e u = u := by
  cases n with
  | ofNat n =>
    exact fixed_nat_unit p e hPrimes n u (hu.trans (Int.cast_natCast n))
  | negSucc n =>
    have hv : ((-u : Rˣ) : R) = ((n+1 : ℕ) : R) := by
      rw [Units.val_neg, hu]
      simp [Int.cast_negSucc, Nat.cast_add]
    have h : (-1 : Rˣ) * (-u) = u := by
      apply Units.ext
      simp
    rw [← h, map_mul, fixed_neg_one p e, fixed_nat_unit p e hPrimes (n+1) (-u) hv]

/-- An automorphism of the p-local units that fixes every prime unit (q)
fixes the whole group, since the sign is the unique nonidentity involution. -/
theorem localUnitMulAut_eq_refl_of_primes (e : Rˣ ≃* Rˣ)
    (hPrimes : ∀ (q : ℕ) [Fact q.Prime] (hpq : p ≠ q), e (primeLocalUnit p q hpq) = primeLocalUnit p q hpq) :
    e = MulEquiv.refl _ := by
  apply MulEquiv.ext
  intro u
  obtain ⟨⟨n, s⟩, hu⟩ := IsLocalization.surj (PLocal.P p).primeCompl (u : R)
  obtain ⟨v, hv⟩ := IsLocalization.map_units R s
  have intCast (a : ℤ) : (algebraMap ℤ R) a = (a : R) :=
    map_intCast (algebraMap ℤ R) a
  have h : ((u * v : Rˣ) : R) = (n : R) :=
    (congrArg ((u : R) * ·) hv).trans (hu.trans (intCast n))
  have hv' : (v : R) = ((s : ℤ) : R) := hv.trans (intCast s)
  have h' := fixed_int_unit p e hPrimes n (u * v) h
  rw [map_mul, fixed_int_unit p e hPrimes (s : ℤ) v hv'] at h'
  exact mul_right_cancel h'

end StableAdams.PLocalStableAdamsConjecture
