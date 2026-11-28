module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Integrality is detected at prime elements of a UFD

`mem_range_of_forall_prime`: in a UFD `A` with fraction field `K`, if for every prime `p` some
`s ∉ (p)` has `s x ∈ A`, then `x ∈ A`.
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {A K : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field K]
  [Algebra A K] [IsFractionRing A K]

/-- **Elements integral at every prime element are integral.** -/
theorem mem_range_of_forall_prime (x : K)
    (hx : ∀ p : A, Prime p → ∃ s a : A, ¬ p ∣ s ∧ algebraMap A K s * x = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = x := by
  classical
  obtain ⟨n, d, hnd, hx'⟩ := IsFractionRing.exists_reduced_fraction A x
  have hd0 : (d : A) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hd' : algebraMap A K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  rw [IsFractionRing.mk'_eq_div] at hx'
  subst hx'
  by_cases hdu : IsUnit (d : A)
  · obtain ⟨u, hu⟩ := hdu
    refine ⟨n * ↑u⁻¹, ?_⟩
    rw [eq_div_iff hd', map_mul, mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, mul_one]
  · obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0
    have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hp
    obtain ⟨s, a, hps, hsa⟩ := hx p hpp
    have heq : s * n = a * d := by
      apply IsFractionRing.injective A K
      rw [mul_div_assoc', div_eq_iff hd'] at hsa
      rw [map_mul, map_mul, hsa]
    have hpn : p ∣ n := by
      have : p ∣ s * n := heq ▸ dvd_mul_of_dvd_right hpd a
      exact (hpp.dvd_or_dvd this).resolve_left hps
    exact absurd (hnd hpn hpd) hp.not_isUnit

/-- Divisors all of whose prime factors divide elements of `S` divide an element of `S`. -/
theorem exists_dvd_mem_of_prime_factors (S : Submonoid A) (d : A) (hd : d ≠ 0)
    (h : ∀ p : A, Prime p → p ∣ d → ∃ σ ∈ S, p ∣ σ) : ∃ σ ∈ S, d ∣ σ := by
  classical
  induction d using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hd
  | h₂ u hu => exact ⟨1, S.one_mem, hu.dvd⟩
  | h₃ a p ha hp ih =>
    obtain ⟨σ₁, hσ₁, h₁⟩ := h p hp (dvd_mul_right p a)
    obtain ⟨σ₂, hσ₂, h₂⟩ := ih (right_ne_zero_of_mul hd) fun q hq hqa =>
      h q hq (dvd_mul_of_dvd_right hqa p)
    exact ⟨σ₁ * σ₂, S.mul_mem hσ₁ hσ₂, mul_dvd_mul h₁ h₂⟩

/-- **Membership in a localization is detected at prime elements.** If `x` is integral at every
prime not dividing any element of `S`, then `σ x ∈ A` for some `σ ∈ S`. -/
theorem exists_mem_smul_of_forall_prime (S : Submonoid A) (x : K)
    (hx : ∀ p : A, Prime p → (∀ σ ∈ S, ¬ p ∣ σ) →
      ∃ s a : A, ¬ p ∣ s ∧ algebraMap A K s * x = algebraMap A K a) :
    ∃ σ ∈ S, ∃ a : A, algebraMap A K σ * x = algebraMap A K a := by
  classical
  obtain ⟨n, d, hnd, hx'⟩ := IsFractionRing.exists_reduced_fraction A x
  have hd0 : (d : A) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hd' : algebraMap A K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  rw [IsFractionRing.mk'_eq_div] at hx'
  subst hx'
  obtain ⟨σ, hσ, k, hk⟩ := exists_dvd_mem_of_prime_factors S d hd0 fun p hp hpd => by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, a, hps, hsa⟩ := hx p hp fun σ hσ h' => hcon σ hσ h'
    have heq : s * n = a * d := by
      apply IsFractionRing.injective A K
      rw [mul_div_assoc', div_eq_iff hd'] at hsa
      rw [map_mul, map_mul, hsa]
    have hpn : p ∣ n := by
      have : p ∣ s * n := heq ▸ dvd_mul_of_dvd_right hpd a
      exact (hp.dvd_or_dvd this).resolve_left hps
    exact hp.not_isUnit (hnd hpn hpd)
  refine ⟨σ, hσ, k * n, ?_⟩
  rw [hk, map_mul, map_mul]
  field_simp

end AnalyticNormal

end StableAdams.EtaleHomotopyType
