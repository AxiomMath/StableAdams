module

public import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic étaleness over an arbitrary domain base in characteristic zero

Let `R` be a domain over `ℚ` and `A` a domain finite over `R` with injective structure map.

* `exists_mul_eq_base`: a nonzero element of `A` divides a nonzero element of `R`. This is the
  constant-term trick on an integral equation, as in `exists_mul_eq_poly` with `ℂ[t]` replaced by any
  domain.
* `isEtaleAt_bot'`: `A` is étale over `R` at the zero prime.
* **`exists_etale_away_base`**: there is a nonzero `Δ ∈ R` such that `A[1/Δ]` is étale over `R`, and
  over `R[1/Δ]`.

These are the generic-étaleness inputs for a Noether normalization `ℂ[x₁, …, xₙ] → B` of any dimension.
-/

noncomputable section

open Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

/-- A nonzero integral element of a domain divides a nonzero element of the base. -/
theorem exists_mul_eq_base {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
    {a : A} (ha : a ≠ 0) (hint : IsIntegral R a) :
    ∃ (b : A) (r : R), r ≠ 0 ∧ a * b = algebraMap R A r := by
  obtain ⟨P₁, hP₁m, hP₁⟩ := hint
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  have hP₁0 : P₁ ≠ 0 := hP₁m.ne_zero
  obtain ⟨P, hsplit, hndvd⟩ := P₁.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP₁0 0
  have h0 : P.coeff 0 ≠ 0 := by
    intro h
    apply hndvd
    rw [dvd_iff_isRoot, IsRoot.def, ← coeff_zero_eq_eval_zero, h]
  have hP : Polynomial.aeval a P = 0 := by
    have h1 : Polynomial.eval₂ (algebraMap R A) a P₁ = 0 := hP₁
    rw [hsplit, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ ha)
  refine ⟨-(Polynomial.aeval a P.divX), P.coeff 0, h0, ?_⟩
  have hsplit' := Polynomial.X_mul_divX_add P
  rw [← hsplit', map_add, map_mul, aeval_X, aeval_C] at hP
  linear_combination (-1 : A) * hP

variable {R A : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] [CommRing A] [IsDomain A]
  [Algebra R A] [Module.Finite R A]

/-- **Étale at the generic point.** -/
theorem isEtaleAt_bot' (hinj : Function.Injective (algebraMap R A)) :
    Algebra.IsEtaleAt R (⊥ : Ideal A) := by
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hinj
  let K := FractionRing R
  let L := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap
    ((algebraMap R K).comp (algebraMap ℚ R)).injective
  have : FiniteDimensional K L := inferInstance
  have : Algebra.IsSeparable K L := inferInstance
  have h1 : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have h2 : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have h3 : Algebra.FormallyEtale R L := Algebra.FormallyEtale.comp R K L
  have hloc : IsLocalization (⊥ : Ideal A).primeCompl L := by
    rw [Ideal.primeCompl_bot]; infer_instance
  let e : L ≃ₐ[A] Localization.AtPrime (⊥ : Ideal A) :=
    IsLocalization.algEquiv (⊥ : Ideal A).primeCompl L (Localization.AtPrime (⊥ : Ideal A))
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars R)

variable [IsNoetherianRing R]

/-- **Generic étaleness**: some nonzero `Δ ∈ R` has `A[1/Δ]` étale over `R`. -/
theorem exists_etale_away_base (hinj : Function.Injective (algebraMap R A)) :
    ∃ Δ : R, Δ ≠ 0 ∧ Algebra.Etale R (Localization.Away (algebraMap R A Δ)) := by
  have : Algebra.IsEtaleAt R (⊥ : Ideal A) := isEtaleAt_bot' hinj
  have : Algebra.FinitePresentation R A :=
    (Algebra.FinitePresentation.of_finiteType (R := R)).1 inferInstance
  obtain ⟨f, hf, hfet⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal A)
  have hf0 : f ≠ 0 := fun h => hf (h ▸ (⊥ : Ideal A).zero_mem)
  obtain ⟨b, Δ, hΔ, hfb⟩ := exists_mul_eq_base hf0 (Algebra.IsIntegral.isIntegral (R := R) f)
  refine ⟨Δ, hΔ, ?_⟩
  have h1 := (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := R) (f := f)).2 hfet
  have h2 : (PrimeSpectrum.basicOpen (algebraMap R A Δ) : Set (PrimeSpectrum A)) ⊆
      Algebra.etaleLocus R A := by
    intro x hx
    apply h1
    rw [← hfb, PrimeSpectrum.basicOpen_mul] at hx
    exact hx.1
  exact (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := R) (f := algebraMap R A Δ)).1 h2

end Artin

end StableAdams.EtaleHomotopyType
