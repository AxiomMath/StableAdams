module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Idempotents modulo a monic polynomial over an integrally closed domain

Let `O` be an integrally closed domain with fraction field `K`, `μ ∈ O[X]` monic, and `ê ∈ K[X]`
with `μ ∣ ê (ê - 1)` (that is, `ê` is idempotent modulo `μ`).

* `exists_monic_factors_of_idem`: `μ = q₁ q₂` with `q₁, q₂ ∈ O[X]` monic, `q₁ ∣ ê - 1` and
  `q₂ ∣ ê` over `K`. The factors are the gcds of `μ` with `ê - 1` and `ê`, lifted by Gauss's lemma.
* **`exists_dvd_derivative_mul_sub`**: `μ ∣ μ' ê - w` over `K` for some `w ∈ O[X]`; namely
  `w = q₁' q₂`.
-/

noncomputable section

open Polynomial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {O K : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- Monic divisors of monic polynomials over `O` lift to `O`. -/
lemma exists_lift_of_monic_dvd {μ : O[X]} (hμ : μ.Monic) {m : K[X]} (hm : m.Monic)
    (hd : m ∣ μ.map (algebraMap O K)) : ∃ q : O[X], q.Monic ∧ q.map (algebraMap O K) = m := by
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hμ hd
  rw [hm.leadingCoeff, C_1, mul_one] at hq
  refine ⟨q, ?_, hq⟩
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have h1 : (q.map (algebraMap O K)).leadingCoeff = 1 := by rw [hq]; exact hm
  rw [leadingCoeff_map_of_injective hinj] at h1
  exact (map_eq_one_iff _ hinj).1 h1

open Classical in
/-- **Factorization attached to an idempotent.** -/
theorem exists_monic_factors_of_idem {μ : O[X]} (hμ : μ.Monic) {ê : K[X]}
    (hê : μ.map (algebraMap O K) ∣ ê * (ê - 1)) :
    ∃ q₁ q₂ : O[X], q₁.Monic ∧ q₂.Monic ∧ q₁ * q₂ = μ ∧
      q₁.map (algebraMap O K) ∣ ê - 1 ∧ q₂.map (algebraMap O K) ∣ ê := by
  set μK := μ.map (algebraMap O K)
  have hμK : μK.Monic := hμ.map _
  have hμK0 : μK ≠ 0 := hμK.ne_zero
  set m₁ := gcd μK (ê - 1)
  set m₂ := gcd μK ê
  have hm₁0 : m₁ ≠ 0 := fun h => hμK0 ((gcd_eq_zero_iff _ _).1 h).1
  have hm₂0 : m₂ ≠ 0 := fun h => hμK0 ((gcd_eq_zero_iff _ _).1 h).1
  have hm₁ : m₁.Monic := by
    have := monic_normalize hm₁0
    rwa [normalize_gcd] at this
  have hm₂ : m₂.Monic := by
    have := monic_normalize hm₂0
    rwa [normalize_gcd] at this
  have hcop : IsCoprime m₁ m₂ := by
    have h : IsCoprime (ê - 1) ê := ⟨-1, 1, by ring⟩
    exact (h.of_isCoprime_of_dvd_left (gcd_dvd_right _ _)).of_isCoprime_of_dvd_right
      (gcd_dvd_right _ _)
  have h1 : μK ∣ m₁ * m₂ := by
    have := dvd_gcd_mul_of_dvd_mul (k := μK) (m := ê - 1) (n := ê) (by rwa [mul_comm])
    exact dvd_mul_gcd_of_dvd_mul this
  have h2 : m₁ * m₂ ∣ μK := hcop.mul_dvd (gcd_dvd_left _ _) (gcd_dvd_left _ _)
  have heq : m₁ * m₂ = μK :=
    eq_of_monic_of_associated (hm₁.mul hm₂) hμK (associated_of_dvd_dvd h2 h1)
  obtain ⟨q₁, hq₁m, hq₁⟩ := exists_lift_of_monic_dvd hμ hm₁ (gcd_dvd_left _ _)
  obtain ⟨q₂, hq₂m, hq₂⟩ := exists_lift_of_monic_dvd hμ hm₂ (gcd_dvd_left _ _)
  refine ⟨q₁, q₂, hq₁m, hq₂m, ?_, by rw [hq₁]; exact gcd_dvd_right _ _,
    by rw [hq₂]; exact gcd_dvd_right _ _⟩
  apply map_injective _ (IsFractionRing.injective O K)
  rw [Polynomial.map_mul, hq₁, hq₂, heq]

/-- **Derivative times an idempotent is integral modulo `μ`.** -/
theorem exists_dvd_derivative_mul_sub {μ : O[X]} (hμ : μ.Monic) {ê : K[X]}
    (hê : μ.map (algebraMap O K) ∣ ê * (ê - 1)) :
    ∃ w : O[X], μ.map (algebraMap O K) ∣
      (derivative μ).map (algebraMap O K) * ê - w.map (algebraMap O K) := by
  obtain ⟨q₁, q₂, -, -, hq, h₁, h₂⟩ := exists_monic_factors_of_idem hμ hê
  refine ⟨derivative q₁ * q₂, ?_⟩
  rw [← hq, derivative_mul]
  simp only [Polynomial.map_mul, Polynomial.map_add, derivative_map]
  set a := q₁.map (algebraMap O K)
  set b := q₂.map (algebraMap O K)
  set da := (derivative q₁).map (algebraMap O K)
  set db := (derivative q₂).map (algebraMap O K)
  have : (da * b + a * db) * ê - da * b = b * (da * (ê - 1)) + a * (db * ê) := by ring
  rw [this]
  exact dvd_add (by rw [mul_comm a b]; exact mul_dvd_mul_left b (dvd_mul_of_dvd_right h₁ _))
    (mul_dvd_mul_left a (dvd_mul_of_dvd_right h₂ _))

end AnalyticNormal

end StableAdams.EtaleHomotopyType
