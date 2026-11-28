module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Unibranch.IdempotentModMonic

@[expose] public section

/-!
# Reducing idempotent denominators to the resultant

Let `O` be an integrally closed domain with fraction field `K`, and `T` an `O`-algebra without
`O`-torsion. Let `θ ∈ T` and `μ ∈ O[X]` monic, with `μ(θ) = 0` and `ker (aeval θ) ⊆ (μ)`. Suppose
`r ∈ O` is nonzero with `μ p + μ' q = r` and `r^k T ⊆ O[θ]`.

**`exists_resultant_mul_eq`**: if `ρ ≠ 0` and `s² = ρ s` in `T`, then `r s = ρ x` for some
`x ∈ O[θ]`. Writing `r^k s = Q(θ)`, the polynomial `ê = Q / (r^k ρ)` is idempotent modulo `μ`, so
`μ' ê ≡ w` with `w ∈ O[X]` (`exists_dvd_derivative_mul_sub`). Multiply by `q`.
-/

noncomputable section

open Polynomial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {O K : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- Divisibility by a monic polynomial descends from the fraction field. -/
lemma dvd_of_map_dvd {μ p : O[X]} (hμ : μ.Monic) (h : μ.map (algebraMap O K) ∣ p.map (algebraMap O K)) :
    μ ∣ p := by
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  rw [← modByMonic_eq_zero_iff_dvd hμ]
  have h1 := (modByMonic_eq_zero_iff_dvd (hμ.map (algebraMap O K))).2 h
  rw [← map_modByMonic _ hμ] at h1
  exact (Polynomial.map_eq_zero_iff hinj).1 h1

/-- **The resultant clears idempotent denominators.** -/
theorem exists_resultant_mul_eq {T : Type*} [CommRing T] [Algebra O T]
    (htf : ∀ u : O, u ≠ 0 → ∀ t : T, u • t = 0 → t = 0) {θ : T} {μ : O[X]} (hμ : μ.Monic)
    (hμθ : aeval θ μ = 0) (hker : ∀ q : O[X], aeval θ q = 0 → μ ∣ q) {r : O} (hr : r ≠ 0)
    {p q : O[X]} (hpq : μ * p + derivative μ * q = C r) {k : ℕ}
    (hk : ∀ t : T, ∃ Q : O[X], aeval θ Q = r ^ k • t) {ρ : O} (hρ : ρ ≠ 0) {s : T}
    (hs : s * s = ρ • s) : ∃ w : O[X], r • s = ρ • aeval θ w := by
  let K := FractionRing O
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  obtain ⟨Q, hQ⟩ := hk s
  set c := r ^ k * ρ with hcdef
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hr) hρ
  have hcK : algebraMap O K c ≠ 0 := (map_ne_zero_iff _ hinj).2 hc
  have hs' : s * s = algebraMap O T ρ * s := by rw [hs, Algebra.smul_def]
  have hQ' : aeval θ Q = algebraMap O T (r ^ k) * s := by rw [hQ, Algebra.smul_def]
  -- `Q² - c Q` vanishes at `θ`
  have h0 : aeval θ (Q * Q - C c * Q) = 0 := by
    rw [map_sub, map_mul, map_mul, hQ', aeval_C, hcdef, map_mul]
    linear_combination (algebraMap O T (r ^ k)) ^ 2 * hs'
  have hdvd := hker _ h0
  -- the idempotent modulo `μ`
  set u : K[X] := C (algebraMap O K c)⁻¹ with hudef
  set v : K[X] := C (algebraMap O K c) with hvdef
  have huv : v * u = 1 := by rw [hudef, hvdef, ← C_mul, mul_inv_cancel₀ hcK, C_1]
  set Qb := Q.map (algebraMap O K)
  set ê : K[X] := u * Qb
  have hê : μ.map (algebraMap O K) ∣ ê * (ê - 1) := by
    have h1 : ê * (ê - 1) = u ^ 2 * (Q * Q - C c * Q).map (algebraMap O K) := by
      simp only [ê, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, ← hvdef]
      linear_combination (u * Qb) * huv
    rw [h1]
    exact dvd_mul_of_dvd_right (Polynomial.map_dvd _ hdvd) _
  obtain ⟨w₀, hw₀⟩ := exists_dvd_derivative_mul_sub hμ hê
  -- clear the denominator
  have h2 : μ ∣ derivative μ * Q - C c * w₀ := by
    apply dvd_of_map_dvd (K := FractionRing O) hμ
    have : (derivative μ * Q - C c * w₀).map (algebraMap O K) =
        v * ((derivative μ).map (algebraMap O K) * ê - w₀.map (algebraMap O K)) := by
      simp only [ê, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, ← hvdef]
      linear_combination (-((derivative μ).map (algebraMap O K) * Qb)) * huv
    rw [this]
    exact dvd_mul_of_dvd_right hw₀ _
  obtain ⟨H, hH⟩ := h2
  have h3 : aeval θ (derivative μ) * aeval θ Q = algebraMap O T c * aeval θ w₀ := by
    have := congrArg (aeval θ) hH
    simp only [map_sub, map_mul, hμθ, zero_mul, aeval_C] at this
    exact sub_eq_zero.1 this
  -- cancel `r^k`
  have h4 : aeval θ (derivative μ) * s = ρ • aeval θ w₀ := by
    rw [← sub_eq_zero]
    apply htf (r ^ k) (pow_ne_zero _ hr)
    rw [hQ', hcdef, map_mul] at h3
    simp only [Algebra.smul_def]
    linear_combination h3
  refine ⟨q * w₀, ?_⟩
  have hb := congrArg (aeval θ) hpq
  simp only [map_add, map_mul, hμθ, zero_mul, zero_add, aeval_C] at hb
  simp only [Algebra.smul_def, map_mul] at h4 ⊢
  linear_combination (-s) * hb + (aeval θ q) * h4

end AnalyticNormal

end StableAdams.EtaleHomotopyType
