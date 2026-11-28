module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Localizations of a UFD at prime elements are discrete valuation rings

`isDiscreteValuationRing_atPrime`: for a prime `p` of a UFD `A`, `A_{(p)}` is a DVR with
uniformizer `p`. Every nonzero `a / s` is `p^n · (a' / s)` with `p ∤ a'`, and `a' / s` is a unit.
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] {p : A}

/-- Every nonzero element of `A_{(p)}` is a unit times a power of `p`. -/
theorem exists_associated_pow_atPrime (hp : Prime p) [(Ideal.span {p}).IsPrime]
    {x : Localization.AtPrime (Ideal.span {p})} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated (algebraMap A (Localization.AtPrime (Ideal.span {p})) p ^ n) x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {p}).primeCompl x
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (IsLocalization.mk'_zero _)
  obtain ⟨n, a', ha', rfl⟩ := WfDvdMonoid.max_power_factor ha hp.irreducible
  have hu : IsUnit (IsLocalization.mk' (Localization.AtPrime (Ideal.span {p})) a' s) := by
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    change a' ∉ Ideal.span {p}
    rwa [Ideal.mem_span_singleton]
  refine ⟨n, hu.unit, ?_⟩
  simp only [IsUnit.unit_spec]
  rw [← map_pow, ← IsLocalization.mk'_one (M := (Ideal.span {p}).primeCompl), ←
    IsLocalization.mk'_mul, one_mul]

/-- **`A_{(p)}` is a discrete valuation ring.** -/
theorem isDiscreteValuationRing_atPrime (hp : Prime p) [(Ideal.span {p}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {p})) := by
  set ϖ := algebraMap A (Localization.AtPrime (Ideal.span {p})) p with hϖdef
  have hϖu : ¬ IsUnit ϖ := by
    rw [hϖdef, IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (Ideal.span {p}))
      (Ideal.span {p}) p]
    intro h
    exact h (Ideal.mem_span_singleton_self p)
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    have := (IsLocalization.to_map_eq_zero_iff (Localization.AtPrime (Ideal.span {p}))
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {p}))).1 h
    exact hp.ne_zero this
  have hassoc : ∀ {x : Localization.AtPrime (Ideal.span {p})}, x ≠ 0 →
      ∃ n : ℕ, Associated (ϖ ^ n) x := fun hx => exists_associated_pow_atPrime hp hx
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨ϖ, ?_, hassoc⟩
  refine ⟨hϖu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hϖ0 hab
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hϖ0 hab
  obtain ⟨i, u, hu⟩ := hassoc ha0
  obtain ⟨j, v, hv⟩ := hassoc hb0
  have key : ϖ = ϖ ^ (i + j) * ↑(u * v) := by
    rw [Units.val_mul, pow_add]
    calc ϖ = a * b := hab
      _ = (ϖ ^ i * ↑u) * (ϖ ^ j * ↑v) := by rw [hu, hv]
      _ = _ := by ring
  rcases i with _ | i
  · left; rw [← hu, pow_zero, one_mul]; exact u.isUnit
  rcases j with _ | j
  · right; rw [← hv, pow_zero, one_mul]; exact v.isUnit
  exfalso
  apply hϖu
  have h1 : ϖ * (1 - ϖ ^ (i + j + 1) * ↑(u * v)) = 0 := by
    have : ϖ ^ (i + 1 + (j + 1)) = ϖ * ϖ ^ (i + j + 1) := by ring
    rw [this] at key
    linear_combination key
  have h2 := (mul_eq_zero.1 h1).resolve_left hϖ0
  have h3 : ϖ * (ϖ ^ (i + j) * ↑(u * v)) = 1 := by linear_combination -h2
  exact isUnit_iff_exists_inv.2 ⟨_, h3⟩

end AnalyticNormal

end StableAdams.EtaleHomotopyType
