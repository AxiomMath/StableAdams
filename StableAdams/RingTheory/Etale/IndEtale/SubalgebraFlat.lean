module

public import StableAdams.RingTheory.Henselian.Join.TensorProduct.PrimeQuotient
public import StableAdams.RingTheory.Henselian.Join.IntegrallyClosed
public import Mathlib

@[expose] public section

/-!
# Minimal primes of flat algebras lie over `(0)`

`comap_eq_bot_of_mem_minimalPrimes`: for `T` flat over a domain `A`, every minimal prime of `T`
lies over `(0)`.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing
open scoped TensorProduct

universe u

variable {Ω : Type u} [Field Ω] {A : Subring Ω}

/-- **Minimal primes of a flat algebra over a domain lie over `(0)`.** -/
theorem comap_eq_bot_of_mem_minimalPrimes {R T : Type*} [CommRing R] [IsDomain R] [CommRing T]
    [Algebra R T] [Module.Flat R T] {Q : Ideal T} (hQ : Q ∈ minimalPrimes T) :
    Q.comap (algebraMap R T) = ⊥ := by
  ext a
  simp only [Ideal.mem_comap, Submodule.mem_bot]
  refine ⟨fun ha => ?_, fun ha => by rw [ha, map_zero]; exact Q.zero_mem⟩
  by_contra ha0
  have hdisj := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ
  apply Set.disjoint_left.1 hdisj ha
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_right]
  intro t ht
  have : a • t = 0 := by rw [Algebra.smul_def, mul_comm, ht]
  exact (smul_eq_zero.1 this).resolve_left ha0

variable [IsAlgClosed Ω] {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → Subalgebra A Ω)
  [∀ i, HenselianLocalRing (B i)] (e : ∀ i, IndEtaleIn A (B i).toSubring)
  {T : Type u} [CommRing T] [Algebra A T] (f : ∀ i, B i →ₐ[A] T)
  (hgen : ⨆ i, (f i).range = ⊤)

end StableAdams.HenselianJoin
