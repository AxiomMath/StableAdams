module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

/-!
# The coefficient ring `ℤ_{(p)}`
-/

namespace StableAdams.ArithmeticFractureSquare.PLocal

variable (p : ℕ) [hp : Fact p.Prime]

/-- `P = (p) ⊂ ℤ`. -/
abbrev P : Ideal ℤ := Ideal.span {(p : ℤ)}

theorem natCast_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out

instance : (P p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr (natCast_prime p)

instance : (P p).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (natCast_prime p).irreducible

theorem P_ne_bot : P p ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.out.ne_zero

/-- `R = ℤ_{(p)} = Localization.AtPrime (p)`. -/
abbrev R : Type := Localization.AtPrime (P p)

instance : IsDiscreteValuationRing (R p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (P_ne_bot p) _

/-- The image of `p` in `R`. -/
noncomputable abbrev pR : R p := algebraMap ℤ (R p) p

theorem maximalIdeal_eq : IsLocalRing.maximalIdeal (R p) = Ideal.span {pR p} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (P p) (R p), Ideal.map_span,
    Set.image_singleton]

theorem pR_ne_zero : pR p ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap ℤ (R p)) :=
    IsLocalization.injective (R p) (P p).primeCompl_le_nonZeroDivisors
  have : ((p : ℤ)) = 0 := hinj (by rw [map_zero]; exact h)
  exact hp.out.ne_zero (by exact_mod_cast this)

theorem irreducible_pR : Irreducible (pR p) :=
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (pR_ne_zero p)
    (maximalIdeal_eq p)

theorem eq_unit_mul_pow (a : R p) (ha : a ≠ 0) : ∃ (u : (R p)ˣ) (j : ℕ), a = u * pR p ^ j := by
  obtain ⟨j, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha (irreducible_pR p)
  exact ⟨u, j, h⟩

/-- `R / pR ≃ ZMod p`. -/
noncomputable def residueEquiv : R p ⧸ Ideal.span {pR p} ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (maximalIdeal_eq p).symm).trans <|
    (RingEquiv.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField (P p))).symm.trans
      (Int.quotientSpanNatEquivZMod p)

theorem residueEquiv_algebraMap (n : ℤ) :
    residueEquiv p (Ideal.Quotient.mk _ (algebraMap ℤ (R p) n)) = (n : ZMod p) := by
  have h : (RingEquiv.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField (P p)))
      (Ideal.Quotient.mk _ n) = IsLocalRing.residue (R p) (algebraMap ℤ (R p) n) := rfl
  change (Int.quotientSpanNatEquivZMod p) ((RingEquiv.ofBijective _
    (Ideal.bijective_algebraMap_quotient_residueField (P p))).symm
      (IsLocalRing.residue (R p) (algebraMap ℤ (R p) n))) = n
  rw [← h, RingEquiv.symm_apply_apply]
  simp

end StableAdams.ArithmeticFractureSquare.PLocal
