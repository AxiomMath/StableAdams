/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Krull dimension under integral extensions

The pinned Mathlib has lying-over and going-up (`Ideal.exists_ideal_over_prime_of_isIntegral`) and incomparability
(`Ideal.comap_lt_comap_of_integral_mem_sdiff`), but not their consequences for `ringKrullDim`. For an integral
algebra `R → S`:

* **`ringKrullDim_le_of_isIntegral`**: `dim S ≤ dim R`, since contraction of primes is strictly monotone;
* `exists_ltSeries_lift`, **`ringKrullDim_le_of_injective`**: `dim R ≤ dim S` when `R → S` is injective. Chains
  lift by lying-over and going-up.
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section dim

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

/-- **`dim S ≤ dim R` for an integral extension.** -/
theorem ringKrullDim_le_of_isIntegral : ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (fun q : PrimeSpectrum S => PrimeSpectrum.comap (algebraMap R S) q) ?_
  intro a b hab
  have hab' : a.asIdeal < b.asIdeal := hab
  obtain ⟨hle, x, hxb, hxa⟩ := SetLike.lt_iff_le_and_exists.mp hab'
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxb, hxa⟩ (Algebra.IsIntegral.isIntegral x)

/-- Chains of primes lift along an injective integral extension. -/
theorem exists_ltSeries_lift (hinj : Function.Injective (algebraMap R S)) (p : LTSeries (PrimeSpectrum R)) :
    ∃ q : LTSeries (PrimeSpectrum S), q.length = p.length ∧
      q.last.asIdeal.comap (algebraMap R S) = p.last.asIdeal := by
  induction p using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨Q, -, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal (⊥ : Ideal S) (by
      rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]
      exact bot_le)
    exact ⟨RelSeries.singleton _ ⟨Q, hQ⟩, rfl, hQx⟩
  | snoc p x hx ih =>
    obtain ⟨q, hlen, hlast⟩ := ih
    have hx' : p.last < x := hx
    obtain ⟨Q, hQge, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal q.last.asIdeal (by
      rw [Ideal.under_def, hlast]
      exact le_of_lt hx')
    have hlt : q.last < (⟨Q, hQ⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne hQge fun h => ?_
      have h' : q.last.asIdeal = Q := congrArg PrimeSpectrum.asIdeal h
      have : p.last = x := PrimeSpectrum.ext (hlast.symm.trans (h' ▸ hQx))
      exact lt_irrefl _ (this ▸ hx')
    refine ⟨q.snoc ⟨Q, hQ⟩ hlt, ?_, ?_⟩
    · simp [hlen]
    · simpa using hQx

/-- **`dim R ≤ dim S` for an injective integral extension.** -/
theorem ringKrullDim_le_of_injective (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  refine iSup_le fun p => ?_
  obtain ⟨q, hq, -⟩ := exists_ltSeries_lift hinj p
  rw [← hq]
  exact le_iSup (fun q : LTSeries (PrimeSpectrum S) => (q.length : WithBot ℕ∞)) q

end dim

lemma ringKrullDim_mvPolynomial_fin (n : ℕ) : ringKrullDim (MvPolynomial (Fin n) ℂ) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, zero_add]
  rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
