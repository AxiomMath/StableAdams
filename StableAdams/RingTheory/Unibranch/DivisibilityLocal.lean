module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import StableAdams.RingTheory.UniqueFactorizationDomain.IntegralAtPrimeElements
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Divisibility in a normal domain is local at the primes of the base

Let `A` be a UFD over `ℂ` and `B` an integrally closed domain, finite and torsion-free over `A`.

**`exists_eq_smul_of_local`**: for `a ∈ A∖0` and `b ∈ B`, suppose that for every prime `f ∣ a`
some `σ ∉ (f)` has `σ b ∈ a B`. Then `b ∈ a B`. The element `b / a` of the fraction field is
integral at every prime of `A` (`isIntegral_of_forall_prime`), hence lies in `B`.
-/

noncomputable section

open Polynomial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

attribute [local instance] FractionRing.liftAlgebra

variable {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]
  [UniqueFactorizationMonoid A]
  [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Module.Finite A B] [FaithfulSMul A B] [IsIntegrallyClosed B]

/-- **Divisibility by `a` is local at the primes dividing `a`.** -/
theorem exists_eq_smul_of_local {a : A} (ha : a ≠ 0) (b : B)
    (h : ∀ f : A, Prime f → f ∣ a → ∃ σ : A, ¬ f ∣ σ ∧ ∃ b' : B, σ • b = a • b') :
    ∃ b' : B, b = a • b' := by
  classical
  set K := FractionRing A
  set L := FractionRing B
  have : FiniteDimensional K L := inferInstance
  have hinjAB : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hinjBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have haL : algebraMap A L a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A B L]
    exact (map_ne_zero_iff _ hinjBL).2 ((map_ne_zero_iff _ hinjAB).2 ha)
  set y : L := algebraMap B L b / algebraMap A L a with hydef
  have hyK : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hintB : ∀ b' : B, IsIntegral A (algebraMap B L b') := fun b' =>
    (Algebra.IsIntegral.isIntegral (R := A) b').map (IsScalarTower.toAlgHom A B L)
  have hy : IsIntegral A y := by
    refine isIntegral_of_forall_prime (P := A) (K := K) y hyK fun f hf => ?_
    by_cases hfa : f ∣ a
    · obtain ⟨σ, hσ, b', hb'⟩ := h f hf hfa
      refine ⟨σ, hσ, ?_⟩
      have : algebraMap A L σ * y = algebraMap B L b' := by
        have e := congrArg (algebraMap B L) hb'
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply] at e
        rw [hydef, mul_div_assoc', div_eq_iff haL, e, mul_comm]
      rw [this]
      exact hintB b'
    · refine ⟨a, hfa, ?_⟩
      have : algebraMap A L a * y = algebraMap B L b := by
        rw [hydef, mul_comm, div_mul_cancel₀ _ haL]
      rw [this]
      exact hintB b
  obtain ⟨b'', hb''⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (hy.tower_top (A := B))
  refine ⟨b'', hinjBL ?_⟩
  rw [Algebra.smul_def, map_mul, hb'', ← IsScalarTower.algebraMap_apply, hydef, mul_comm,
    div_mul_cancel₀ _ haL]

end AnalyticNormal

end StableAdams.EtaleHomotopyType
