module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Unibranch.IdempotentDenominatorTensor
import StableAdams.RingTheory.Unibranch.DivisibilityLocalTensor
import StableAdams.RingTheory.Unibranch.PrimeElementReduction
import StableAdams.RingTheory.Unibranch.MonogenicBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Idempotent integrality in `O ⊗_A B`, given the ramified local case

Let `A` be a UFD over `ℂ` and `B` an integrally closed domain, finite and torsion-free over `A`.
Let `O` be a UFD that is a flat `A`-algebra with `A → O` injective.

* `RamifiedLocal A B O`: for primes `f` of `A` and `g` of `O` with `g ∣ f` and `gO ∩ A ⊆ (f)`, and
  `x ∈ O ⊗ B` with `x² = a x` (`a ∈ A∖0`), some `u ∉ (g)` has `u x ∈ a (O ⊗ B)`.
* **`exists_smul_eq_of_ramifiedLocal`**: under `RamifiedLocal`, every `s ∈ O ⊗ B` with `s² = ρ s`
  (`ρ ∈ O∖0`) is divisible by `ρ`.

The proof chains three reductions:
1. Trade `ρ` for the resultant `r ∈ A` (`exists_resultant_smul_eq_tensor`).
2. Use locality at the primes `f ∣ r` (`exists_eq_smul_tensor_of_local`).
3. Reduce to prime elements `g` of `O` (`exists_smul_of_forall_primeO`). There, either
   `g ∤ r` (take `u = r`) or `g ∣ f` (`RamifiedLocal`).
-/

noncomputable section

open Polynomial TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

/-- **The ramified local case** of idempotent integrality. -/
def RamifiedLocal (A B O : Type*) [CommRing A] [CommRing B] [Algebra A B] [CommRing O]
    [Algebra A O] : Prop :=
  ∀ f : A, Prime f → ∀ g : O, Prime g → g ∣ algebraMap A O f →
    (∀ σ : A, ¬ f ∣ σ → ¬ g ∣ algebraMap A O σ) → ∀ a : A, a ≠ 0 →
      ∀ x : O ⊗[A] B, x * x = a • x → ∃ u : O, ¬ g ∣ u ∧ ∃ t : O ⊗[A] B, u • x = algebraMap A O a • t

/-- A prime of `O` dividing a nonzero `r ∈ A`, with `gO ∩ A ⊆ (f)`, divides `f`. -/
lemma dvd_of_dvd_of_comap_le {A O : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing O] [Algebra A O] {f : A} (hf : Prime f) {g : O} (hg : Prime g) {r : A} (hr : r ≠ 0)
    (hgr : g ∣ algebraMap A O r) (hle : ∀ σ : A, ¬ f ∣ σ → ¬ g ∣ algebraMap A O σ) :
    g ∣ algebraMap A O f := by
  classical
  have hmem : ∀ σ : A, σ ∈ (Ideal.span {g}).comap (algebraMap A O) ↔ g ∣ algebraMap A O σ :=
    fun σ => by rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  haveI : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg
  have : ((Ideal.span {g}).comap (algebraMap A O)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hr
  have hr' : (UniqueFactorizationMonoid.factors r).prod * ↑u ∈
      (Ideal.span {g}).comap (algebraMap A O) := by
    rw [hu]; exact (hmem r).2 hgr
  have hprod : (UniqueFactorizationMonoid.factors r).prod ∈
      (Ideal.span {g}).comap (algebraMap A O) := by
    rcases Ideal.IsPrime.mem_or_mem inferInstance hr' with h | h
    · exact h
    · exfalso
      have : algebraMap A O ↑u ∈ Ideal.span {g} := h
      exact hg.not_isUnit (isUnit_of_dvd_unit (Ideal.mem_span_singleton.1 this)
        (u.isUnit.map _))
  obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem inferInstance _).1 hprod
  have hpf : f ∣ p := by
    by_contra h
    exact hle p h ((hmem p).1 hpq)
  have hpp : Prime p := UniqueFactorizationMonoid.prime_of_factor p hp
  obtain ⟨w, hw⟩ := hpf
  have hwu : IsUnit w := by
    rcases hpp.irreducible.isUnit_or_isUnit hw with h | h
    · exact absurd h hf.not_isUnit
    · exact h
  have : algebraMap A O f ∣ algebraMap A O p := ⟨algebraMap A O w, by rw [hw, map_mul]⟩
  have hfp : algebraMap A O p ∣ algebraMap A O f := by
    obtain ⟨w', hw'⟩ := hwu.exists_right_inv
    exact ⟨algebraMap A O w', by rw [hw, map_mul, mul_assoc, ← map_mul, hw', map_one, mul_one]⟩
  exact ((hmem p).1 hpq).trans hfp

attribute [local instance] FractionRing.liftAlgebra

variable {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]
  [UniqueFactorizationMonoid A]
  [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Module.Finite A B] [FaithfulSMul A B] [IsIntegrallyClosed B]
  {O : Type} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O] [Algebra A O]
  [Module.Flat A O]

set_option maxHeartbeats 1600000 in
/-- **Idempotent integrality, given the ramified local case.** -/
theorem exists_smul_eq_of_ramifiedLocal (hinjO : Function.Injective (algebraMap A O))
    (hRL : RamifiedLocal A B O) {ρ : O} (hρ : ρ ≠ 0) {s : O ⊗[A] B} (hs : s * s = ρ • s) :
    ∃ e : O ⊗[A] B, ρ • e = s := by
  classical
  haveI : Module.IsTorsionFree A B := inferInstance
  obtain ⟨r, hr, hgauss⟩ := exists_resultant_smul_eq_tensor (B := B) hinjO
  obtain ⟨x, hrs, hx⟩ := hgauss ρ hρ s hs
  have hx' : x * x = r • x := by rw [hx, algebraMap_smul]
  -- `x ∈ r T`
  obtain ⟨t₀, ht₀⟩ := exists_eq_smul_tensor_of_local hr x fun f hf hfr => by
    refine exists_smul_of_forall_primeO hinjO hf hr x fun g hg hle => ?_
    by_cases hgr : g ∣ algebraMap A O r
    · exact hRL f hf g hg (dvd_of_dvd_of_comap_le hf hg hr hgr hle) hle r hr x hx'
    · exact ⟨algebraMap A O r, hgr, x, rfl⟩
  -- cancel `r`
  refine ⟨t₀, ?_⟩
  have hinjAB : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hrd : Function.Injective fun t : O ⊗[A] B => r • t := by
    refine injective_smul_tensor r fun b₁ b₂ h => ?_
    have h' : algebraMap A B r * b₁ = algebraMap A B r * b₂ := by
      simpa [Algebra.smul_def] using h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ hinjAB).2 hr) h'
  apply hrd
  change r • (ρ • t₀) = r • s
  rw [← algebraMap_smul O r s, hrs, ht₀, smul_comm]

end AnalyticNormal

end StableAdams.EtaleHomotopyType
