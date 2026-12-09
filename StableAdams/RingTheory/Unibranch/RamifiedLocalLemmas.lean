module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Tools for the ramified local case

* `mem_span_pow_of_mul_self_eq`: let `π` be a nonzerodivisor of a commutative ring with `R/(π)`
  reduced, and `u` a unit. If `x² = π^m u x`, then `x ∈ (π^m)`.
* `eq_span_of_le_span`: in a UFD, a nonzero prime inside `(f)`, `f` prime, equals `(f)`.
* `isDiscreteValuationRing_of_under_eq`: let `B` be an integrally closed Noetherian domain, integral
  and torsion-free over a UFD `A`. For a prime `𝔓` of `B` over `(f)`, `B_𝔓` is a DVR: every
  nonzero prime below `𝔓` is `𝔓`, by incomparability.
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

/-- **Idempotent-type elements are divisible by the full power.** -/
theorem mem_span_pow_of_mul_self_eq {R : Type*} [CommRing R] {π : R}
    (hπ : ∀ y : R, π * y = 0 → y = 0)
    (hred : ∀ z : R, z * z ∈ Ideal.span {π} → z ∈ Ideal.span {π}) {u : R} :
    ∀ (m : ℕ) (x : R), x * x = π ^ m * u * x → x ∈ Ideal.span {π ^ m} := by
  intro m
  induction m with
  | zero => intro x _; rw [pow_zero, Ideal.span_singleton_one]; trivial
  | succ m ih =>
    intro x hx
    have h1 : x * x ∈ Ideal.span {π} := by
      rw [hx, Ideal.mem_span_singleton]
      exact ⟨π ^ m * u * x, by ring⟩
    obtain ⟨x₁, rfl⟩ := Ideal.mem_span_singleton.1 (hred x h1)
    have h2 : x₁ * x₁ = π ^ m * u * x₁ := by
      have h3 : π * (π * (x₁ * x₁ - π ^ m * u * x₁)) = 0 := by
        linear_combination hx
      exact sub_eq_zero.1 (hπ _ (hπ _ h3))
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (ih x₁ h2)
    exact Ideal.mem_span_singleton.2 ⟨y, by ring⟩

/-- **Nonzero primes inside a principal prime are equal to it** (UFD). -/
theorem eq_span_of_le_span {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {f : A} (hf : Prime f) {q : Ideal A} (hq : q.IsPrime) (hq0 : q ≠ ⊥)
    (hle : q ≤ Ideal.span {f}) : q = Ideal.span {f} := by
  obtain ⟨p, hpq, hp⟩ := hq.exists_mem_prime_of_ne_bot hq0
  have hfp : f ∣ p := Ideal.mem_span_singleton.1 (hle hpq)
  obtain ⟨w, hw⟩ := hfp
  have hwu : IsUnit w := by
    rcases hp.irreducible.isUnit_or_isUnit hw with h | h
    · exact absurd h hf.not_isUnit
    · exact h
  refine le_antisymm hle ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  obtain ⟨w', hw'⟩ := hwu.exists_right_inv
  have : f = p * w' := by rw [hw, mul_assoc, hw', mul_one]
  rw [SetLike.mem_coe, this]
  exact q.mul_mem_right _ hpq

variable {A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B] [Algebra A B]
  [Algebra.IsIntegral A B]

/-- **Localizations at primes over a height-one prime are DVRs.** -/
theorem isDiscreteValuationRing_of_under_eq (hinj : Function.Injective (algebraMap A B)) {f : A}
    (hf : Prime f) (𝔓 : Ideal B) [𝔓.IsPrime] (h𝔓 : 𝔓.under A = Ideal.span {f}) :
    IsDiscreteValuationRing (Localization.AtPrime 𝔓) := by
  set D := Localization.AtPrime 𝔓
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing 𝔓.primeCompl D inferInstance
  have hfB : algebraMap A B f ∈ 𝔓 := by
    have : f ∈ 𝔓.under A := by rw [h𝔓]; exact Ideal.mem_span_singleton_self f
    exact this
  have hfB0 : algebraMap A B f ≠ 0 := (map_ne_zero_iff _ hinj).2 hf.ne_zero
  have hBD : Function.Injective (algebraMap B D) :=
    IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors 𝔓)
  have hnf : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    intro h
    have hmem : algebraMap B D (algebraMap A B f) ∈ IsLocalRing.maximalIdeal D := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hfB
    rw [h, Ideal.mem_bot] at hmem
    exact hfB0 (hBD (hmem.trans (map_zero _).symm))
  have : IsIntegrallyClosed D :=
    isIntegrallyClosed_of_isLocalization (S := D) 𝔓.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors 𝔓)
  have huniq : ∀ P' : Ideal D, P' ≠ ⊥ → P'.IsPrime → P' = IsLocalRing.maximalIdeal D := by
    intro P' hP'0 hP'
    set q := P'.comap (algebraMap B D)
    have hqP : q.IsPrime := Ideal.comap_isPrime _ _
    have hq𝔓 : q ≤ 𝔓 := by
      intro b hb
      by_contra hb𝔓
      have hu : IsUnit (algebraMap B D b) :=
        IsLocalization.map_units D (⟨b, hb𝔓⟩ : 𝔓.primeCompl)
      exact hP'.ne_top (Ideal.eq_top_of_isUnit_mem _ hb hu)
    have hmap : q.map (algebraMap B D) = P' := IsLocalization.map_under 𝔓.primeCompl D P'
    have hq0 : q ≠ ⊥ := by
      intro h0
      apply hP'0
      rw [← hmap, h0, Ideal.map_bot]
    have hqA0 : q.under A ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot A hq0
    have hqA : q.under A = Ideal.span {f} :=
      eq_span_of_le_span hf (Ideal.comap_isPrime _ _) hqA0
        (h𝔓 ▸ Ideal.comap_mono hq𝔓)
    have hq_eq : q = 𝔓 := by
      by_contra hne
      have hlt : q < 𝔓 := lt_of_le_of_ne hq𝔓 hne
      have := Ideal.IsIntegral.comap_lt_comap (R := A) hlt
      change q.under A < 𝔓.under A at this
      rw [hqA, h𝔓] at this
      exact lt_irrefl _ this
    rw [← hmap, hq_eq, Localization.AtPrime.map_eq_maximalIdeal]
  have h4 : IsIntegrallyClosed D ∧ ∃! P : Ideal D, P ≠ ⊥ ∧ P.IsPrime :=
    ⟨inferInstance, IsLocalRing.maximalIdeal D,
      ⟨fun h => hnf (IsLocalRing.isField_iff_maximalIdeal_eq.2 h), inferInstance⟩,
      fun P' hP' => huniq P' hP'.1 hP'.2⟩
  exact ((IsDiscreteValuationRing.TFAE D hnf).out 4 1).1 h4

end AnalyticNormal

end StableAdams.EtaleHomotopyType
