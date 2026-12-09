module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finiteness of the normalization of a finitely generated domain in characteristic zero

* **`finite_integralClosure_fractionRing`**: let `A` be a domain finitely generated over a field `k`
  of characteristic zero. Its normalization `integralClosure A (FractionRing A)` is a finite
  `A`-module.

  * Noether normalization (`exists_integral_inj_algHom_of_fg`) makes `A` finite over a polynomial
    ring `P`.
  * `Frac A` is then finite-dimensional and separable over `Frac P` (characteristic zero).
  * `IsIntegralClosure.finite` shows the integral closure of the integrally closed Noetherian `P` in
    `Frac A` is finite over `P`. It contains the normalization of `A`, because `A` is integral
    over `P`.

This is the finiteness input of the normalization route to Riemann existence for reduced schemes.
-/

open Algebra Module

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

/-- **The normalization of a finitely generated domain over a field of characteristic zero is
finite.** -/
theorem finite_integralClosure_fractionRing (k A : Type*) [Field k] [CharZero k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin s) k
  let _ : Algebra P A := g.toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral P A := ⟨hint⟩
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType k P A
  have : Module.Finite P A := Algebra.IsIntegral.finite
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hinj
  let K := FractionRing P
  let L := FractionRing A
  have : FiniteDimensional K L := inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  have : Module.Finite P (integralClosure P L) :=
    IsIntegralClosure.finite P K L (integralClosure P L)
  let ι : integralClosure A L →ₗ[P] integralClosure P L :=
    { toFun := fun x => ⟨x.1, isIntegral_trans (R := P) x.1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun x y h =>
    Subtype.ext (congrArg (fun z : integralClosure P L => (z : L)) h)
  have : Module.Finite P (integralClosure A L) := Module.Finite.of_injective ι hι
  exact Module.Finite.of_restrictScalars_finite P A _

end Artin

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace Artin

section multi

variable (k A : Type*) [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- The normalization of the component `A ⧸ 𝔭`. -/
abbrev compNorm (p : minimalPrimes A) : Type _ :=
  integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))

/-- **The normalization** `Ã = ∏_{𝔭 minimal} (A ⧸ 𝔭)~`. -/
abbrev normAlg : Type _ := ∀ p : minimalPrimes A, compNorm A p

instance (p : minimalPrimes A) : (p : Ideal A).IsPrime := p.2.isPrime

include k in
lemma finite_compNorm (p : minimalPrimes A) : Module.Finite A (compNorm A p) := by
  have : Module.Finite (A ⧸ (p : Ideal A)) (compNorm A p) :=
    finite_integralClosure_fractionRing k (A ⧸ (p : Ideal A))
  exact Module.Finite.trans (A ⧸ (p : Ideal A)) _

include k in
/-- **The normalization of a finitely generated algebra over a field of characteristic zero is finite.** -/
theorem finite_normAlg : Module.Finite A (normAlg A) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  have := fun p => finite_compNorm k A p
  infer_instance

omit [CharZero k] in
/-- The components of the normalization are integrally closed. -/
lemma isIntegrallyClosed_compNorm (p : minimalPrimes A) : IsIntegrallyClosed (compNorm A p) := by
  have : FiniteDimensional (FractionRing (A ⧸ (p : Ideal A))) (FractionRing (A ⧸ (p : Ideal A))) :=
    inferInstance
  exact integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing (A ⧸ (p : Ideal A)))

omit [Field k] [CharZero k] [Algebra k A] [Algebra.FiniteType k A] in
/-- **The normalization map is surjective on spectra.** -/
theorem surjective_comap_normAlg :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A (normAlg A))) := by
  intro q
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ q.asIdeal)
  let P : minimalPrimes A := ⟨p, hp⟩
  let B := A ⧸ p
  have hker : RingHom.ker (Ideal.Quotient.mk p) ≤ q.asIdeal := by rwa [Ideal.mk_ker]
  have hq' : (q.asIdeal.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hint : Algebra.IsIntegral B (compNorm A P) := inferInstance
  have hinj : Function.Injective (algebraMap B (compNorm A P)) := by
    intro x y h
    exact IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val h)
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := compNorm A P) (q.asIdeal.map (Ideal.Quotient.mk p)) ⊥ (by
      rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  let ev : normAlg A →+* compNorm A P := Pi.evalRingHom _ P
  refine ⟨⟨Q.comap ev, hQ.comap ev⟩, ?_⟩
  ext x
  change x ∈ (Q.comap ev).comap (algebraMap A (normAlg A)) ↔ x ∈ q.asIdeal
  rw [Ideal.comap_comap]
  have hcomp : ev.comp (algebraMap A (normAlg A)) =
      (algebraMap B (compNorm A P)).comp (Ideal.Quotient.mk p) := rfl
  rw [hcomp, ← Ideal.comap_comap, ← Ideal.under_def (A ⧸ p) Q, hQc, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hpq]

end multi

end Artin

end StableAdams.EtaleHomotopyType
