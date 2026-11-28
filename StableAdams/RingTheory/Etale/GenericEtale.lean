module

public import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.Field
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Etale.GenericSmooth

@[expose] public section

/-!
# Generic étaleness of finite reduced algebras in characteristic zero

Noether projections are étale away from a hypersurface (used for elementary fibrations and the dévissage).

Let `P` be a domain of characteristic zero and `S` a reduced finite `P`-algebra.

* **`isEtaleAt_of_comap_eq_bot`**: `S` is étale over `P` at every prime lying over `(0)`. Such a prime is minimal
  (incomparability), so `S_Q` is a field, algebraic and hence separable over `Frac P`;
* **`exists_etale_away`**: (for `P` Noetherian) there is `h ≠ 0` in `P` with `S_h` étale over `P`: the non-étale
  locus is closed, its image in `Spec P` is closed (integrality) and misses the generic point.
-/

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

attribute [local instance] FractionRing.liftAlgebra

variable (P S : Type*) [CommRing P] [IsDomain P] [CharZero P] [CommRing S] [Algebra P S]
  [IsReduced S] [Algebra.IsIntegral P S]

/-- **Étaleness over the generic point.** -/
theorem isEtaleAt_of_comap_eq_bot (Q : Ideal S) [Q.IsPrime]
    (hQ : Q.comap (algebraMap P S) = ⊥) : Algebra.IsEtaleAt P Q := by
  have hmin : Q ∈ minimalPrimes S := by
    refine ⟨⟨inferInstance, bot_le⟩, fun Q' hQ' hle => ?_⟩
    haveI := hQ'.1
    by_contra hne
    have hlt := Ideal.IsIntegral.comap_lt_comap (R := P) (lt_of_le_of_ne hle (fun h => hne (h ▸ le_rfl)))
    rw [show Ideal.under P Q = ⊥ from hQ] at hlt
    exact not_lt_bot hlt
  let L := Localization.AtPrime Q
  letI : Field L := (isField_loc_minimal Q hmin).toField
  have hinj : Function.Injective (algebraMap P L) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hpQ : algebraMap P S p ∉ Q := fun h => hp0 (by
      have : p ∈ Q.comap (algebraMap P S) := h
      rwa [hQ, Ideal.mem_bot] at this)
    have hu := IsLocalization.map_units L (⟨algebraMap P S p, hpQ⟩ : Q.primeCompl)
    rw [← IsScalarTower.algebraMap_apply] at hu
    exact hu.ne_zero hp
  haveI : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective P L).2 hinj
  let K := FractionRing P
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective P K)
  haveI : Algebra.IsAlgebraic K L := by
    refine ⟨fun x => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl x
    have hint : ∀ b : S, IsAlgebraic K (algebraMap S L b) := fun b =>
      (((Algebra.IsIntegral.isIntegral (R := P) b).map (IsScalarTower.toAlgHom P S L)).tower_top
        (A := K)).isAlgebraic
    have h1 : IsLocalization.mk' L (1 : S) s * algebraMap S L s = 1 := by
      rw [IsLocalization.mk'_spec, map_one]
    have : IsLocalization.mk' L a s = algebraMap S L a * (algebraMap S L s)⁻¹ := by
      rw [IsLocalization.mk'_eq_mul_mk'_one, eq_inv_of_mul_eq_one_left h1]
    change IsAlgebraic K (IsLocalization.mk' L a s)
    rw [this]
    exact (hint a).mul ((IsAlgebraic.inv_iff).2 (hint s))
  haveI : PerfectField K := PerfectField.ofCharZero
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  haveI : Algebra.FormallyEtale P K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact Algebra.FormallyEtale.comp P K L

/-- **Generic étaleness**: a reduced finite algebra over a Noetherian domain of characteristic zero is étale
away from a nonzero element of the base. -/
theorem exists_etale_away [IsNoetherianRing P] [Module.Finite P S] :
    ∃ h : P, h ≠ 0 ∧ Algebra.Etale P (Localization.Away (algebraMap P S h)) := by
  haveI : Algebra.FiniteType P S := inferInstance
  haveI : Algebra.FinitePresentation P S := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  set C := (Algebra.etaleLocus P S)ᶜ
  have hC : IsClosed C := (Algebra.isOpen_etaleLocus).isClosed_compl
  have hint : (algebraMap P S).IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  have himg : IsClosed (PrimeSpectrum.comap (algebraMap P S) '' C) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hint C hC
  obtain ⟨t, ht⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 himg
  let g0 : PrimeSpectrum P := ⟨⊥, Ideal.isPrime_bot⟩
  have hg0 : g0 ∉ PrimeSpectrum.comap (algebraMap P S) '' C := by
    rintro ⟨Q, hQC, hQ⟩
    apply hQC
    have hcomap : Q.asIdeal.comap (algebraMap P S) = ⊥ := congrArg PrimeSpectrum.asIdeal hQ
    exact isEtaleAt_of_comap_eq_bot P S Q.asIdeal hcomap
  rw [ht, PrimeSpectrum.mem_zeroLocus] at hg0
  obtain ⟨h, hht, hh0⟩ := Set.not_subset.1 hg0
  refine ⟨h, fun h0 => hh0 (by rw [h0]; exact Ideal.zero_mem _), ?_⟩
  refine (Algebra.basicOpen_subset_etaleLocus_iff_etale).1 fun Q hQ => ?_
  by_contra hQC
  have hmem : PrimeSpectrum.comap (algebraMap P S) Q ∈ PrimeSpectrum.comap (algebraMap P S) '' C :=
    ⟨Q, hQC, rfl⟩
  rw [ht, PrimeSpectrum.mem_zeroLocus] at hmem
  exact hQ (hmem hht)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
