module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.BranchLocalInjectivity
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
import StableAdams.RingTheory.Etale.GenericSmooth
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic étaleness of the branch algebra and the separating polynomial off every component

* **`isEtaleAt_of_comap_minimal`**: a reduced algebra `S`, integral over a reduced `ℂ`-algebra `P`, is étale over
  `P` at every prime over a minimal prime of `P` (the localization is a field algebraic, hence separable, over the
  field `P_η`);
* **`exists_etale_away_avoid`**: a finite algebra `S` over a Noetherian `P` that is étale at every
  prime over finitely many given primes of `P` is étale after inverting some `h` outside all of
  them (prime avoidance in the vanishing ideal of the image of the non-étale locus);
* `isReduced_hypAlg`: `ℂ[x] ⧸ (H)` is reduced for squarefree `H`;
* **`branch_locInj_avoid`**: if the reduced branch algebra `A ⧸ √(G H)` is étale over
  `ℂ[x] ⧸ (H)` at every prime over a prescribed finite set of primes, there is `g` outside each of
  them such that near every branch point off `{g = 0}`, branch points with the same image coincide;
* **`branch_locInj_generic`**: for squarefree `H`, with no étaleness hypothesis, a `g` off every
  minimal prime of `(H)` with full-coordinate separation of the branch locus off `{g = 0}`;
* `minimalPrimes_hyp_finite`, `mem_of_mk_mem_minimal`: minimal primes of `(H)` and of `ℂ[x] ⧸ (H)`.
-/

noncomputable section

open scoped nonZeroDivisors

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

section Generic

/-- **Generic étaleness over the minimal primes of a reduced base.** -/
theorem isEtaleAt_of_comap_minimal {P S : Type*} [CommRing P] [CommRing S] [Algebra ℂ P] [Algebra P S]
    [IsReduced P] [IsReduced S] [Algebra.IsIntegral P S]
    (η : Ideal P) (hη : η ∈ minimalPrimes P) (Q : Ideal S) [Q.IsPrime]
    (hQ : Q.comap (algebraMap P S) = η) :
    Algebra.IsEtaleAt P Q := by
  have : η.IsPrime := hη.1.1
  have : Q.LiesOver η := ⟨hQ.symm⟩
  have hQmin : Q ∈ minimalPrimes S := by
    refine ⟨⟨inferInstance, bot_le⟩, fun Q' hQ' hle => ?_⟩
    have : Q'.IsPrime := hQ'.1
    by_contra hne
    obtain ⟨x, hxQ, hxQ'⟩ := Set.not_subset.1 hne
    have hlt : Q'.comap (algebraMap P S) < Q.comap (algebraMap P S) :=
      Ideal.comap_lt_comap_of_integral_mem_sdiff (R := P) hle ⟨hxQ, hxQ'⟩
      (Algebra.IsIntegral.isIntegral x)
    rw [hQ] at hlt
    exact absurd (hη.2 ⟨Ideal.comap_isPrime _ _, bot_le⟩ hlt.le) (not_le_of_gt hlt)
  let _ : Field (Localization.AtPrime η) := (isField_loc_minimal η hη).toField
  let _ : Field (Localization.AtPrime Q) := (isField_loc_minimal Q hQmin).toField
  let _ := Localization.AtPrime.algebraOfLiesOver η Q
  have hint : ∀ a : S, IsIntegral (Localization.AtPrime η) (algebraMap S (Localization.AtPrime Q) a) := fun a =>
    ((Algebra.IsIntegral.isIntegral (R := P) a).map (IsScalarTower.toAlgHom P S (Localization.AtPrime Q))).tower_top
  have : Algebra.IsIntegral (Localization.AtPrime η) (Localization.AtPrime Q) := by
    constructor
    intro z
    obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    show IsIntegral _ (IsLocalization.mk' (Localization.AtPrime Q) s t)
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine (hint s).mul ?_
    have ht : IsLocalization.mk' (Localization.AtPrime Q) (1 : S) t =
        (algebraMap S (Localization.AtPrime Q) t)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [IsLocalization.mk'_spec, map_one]
    rw [ht]
    exact (IsAlgebraic.inv_iff.2 (hint t).isAlgebraic).isIntegral
  have : CharZero (Localization.AtPrime η) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (Localization.AtPrime η)).injective
  have : Algebra.FormallyEtale (Localization.AtPrime η) (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale P (Localization.AtPrime η) := Algebra.FormallyEtale.of_isLocalization η.primeCompl
  exact Algebra.FormallyEtale.comp P (Localization.AtPrime η) (Localization.AtPrime Q)

/-- **Étaleness away from an element avoiding finitely many primes.** -/
theorem exists_etale_away_avoid (P S : Type*) [CommRing P] [CommRing S] [Algebra P S] [IsNoetherianRing P]
    [Module.Finite P S] (s : Finset (Ideal P)) (hs : ∀ q ∈ s, q.IsPrime)
    (hq : ∀ Q : PrimeSpectrum S, Q.asIdeal.comap (algebraMap P S) ∈ s → Algebra.IsEtaleAt P Q.asIdeal) :
    ∃ h : P, (∀ q ∈ s, h ∉ q) ∧ Algebra.Etale P (Localization.Away (algebraMap P S h)) := by
  classical
  have : Algebra.FiniteType P S := inferInstance
  have : Algebra.FinitePresentation P S := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  set C := (Algebra.etaleLocus P S)ᶜ
  have hC : IsClosed C := (Algebra.isOpen_etaleLocus).isClosed_compl
  have hint : (algebraMap P S).IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  have himg : IsClosed (PrimeSpectrum.comap (algebraMap P S) '' C) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hint C hC
  obtain ⟨t, ht⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 himg
  have hnot : ∀ q ∈ s, ¬ (Ideal.span t ≤ q) := fun q hqs hle => by
    have : q.IsPrime := hs q hqs
    have hmem : (⟨q, inferInstance⟩ : PrimeSpectrum P) ∈ PrimeSpectrum.comap (algebraMap P S) '' C := by
      rw [ht, PrimeSpectrum.mem_zeroLocus]
      exact fun a ha => hle (Ideal.subset_span ha)
    obtain ⟨Q, hQC, hQ⟩ := hmem
    have hQq : Q.asIdeal.comap (algebraMap P S) = q := congrArg PrimeSpectrum.asIdeal hQ
    exact hQC (hq Q (hQq ▸ hqs))
  have hsub : ¬ ((Ideal.span t : Set P) ⊆ ⋃ i ∈ (↑s : Set (Ideal P)), (id i : Ideal P)) := by
    intro h
    by_cases hne : s.Nonempty
    · obtain ⟨a, -⟩ := hne
      obtain ⟨i, his, hi⟩ := (Ideal.subset_union_prime (f := id) a a fun i hi _ _ => hs i hi).1 h
      exact hnot i his hi
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at h
      have h0 : (0 : P) ∈ ((Ideal.span t : Ideal P) : Set P) := (Ideal.span t).zero_mem
      rw [h] at h0
      exact h0
  obtain ⟨h, hht, hhs⟩ := Set.not_subset.1 hsub
  simp only [Set.mem_iUnion, id, exists_prop, not_exists, not_and, Finset.mem_coe] at hhs
  refine ⟨h, fun q hq => hhs q hq, ?_⟩
  refine (Algebra.basicOpen_subset_etaleLocus_iff_etale).1 fun Q hQ => ?_
  by_contra hQC
  have hmem : PrimeSpectrum.comap (algebraMap P S) Q ∈ PrimeSpectrum.comap (algebraMap P S) '' C :=
    ⟨Q, hQC, rfl⟩
  rw [ht, PrimeSpectrum.mem_zeroLocus] at hmem
  exact hQ ((Ideal.span_le.2 hmem) hht)

end Generic

open Topology AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}

/-- The hypersurface algebra of a squarefree polynomial is reduced. -/
instance isReduced_hypAlg {H : MvPolynomial (Fin n) ℂ} [Fact (Squarefree H)] : IsReduced (HypAlg H) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨k, hk⟩ := ha
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hk
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact (Fact.out : Squarefree H).isRadical k b hk

set_option maxHeartbeats 1600000 in
/-- **The separating polynomial off a prescribed finite set of primes of the hypersurface algebra.** -/
theorem branch_locInj_avoid (G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin n) ℂ →+* A).Finite) (H : MvPolynomial (Fin n) ℂ)
    (s : Finset (Ideal (HypAlg H))) (hs : ∀ q ∈ s, q.IsPrime)
    (hEt : letI := (hypBranch G H : HypAlg H →+* A ⧸ (Ideal.span {G H}).radical).toAlgebra
      ∀ Q : PrimeSpectrum (A ⧸ (Ideal.span {G H}).radical),
        Q.asIdeal.comap (algebraMap (HypAlg H) (A ⧸ (Ideal.span {G H}).radical)) ∈ s →
          Algebra.IsEtaleAt (HypAlg H) Q.asIdeal) :
    ∃ g : MvPolynomial (Fin n) ℂ, (∀ q ∈ s, Ideal.Quotient.mk _ g ∉ q) ∧
      ∀ x : AffPt A, x (G H) = 0 → MvPolynomial.eval (coordMap G x) g ≠ 0 →
        ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ y' ∈ W, y (G H) = 0 → y' (G H) = 0 → coordMap G y = coordMap G y' → y = y' := by
  set I := (Ideal.span {G H}).radical
  let ψ := hypBranch G H
  let _ : Algebra (HypAlg H) (A ⧸ I) := (ψ : HypAlg H →+* A ⧸ I).toAlgebra
  have hfin : (ψ : HypAlg H →+* A ⧸ I).Finite := by
    have h1 : ((Ideal.Quotient.mk I).comp (G : MvPolynomial (Fin n) ℂ →+* A)).Finite :=
      RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hG
    have h2 : (Ideal.Quotient.mk I).comp (G : MvPolynomial (Fin n) ℂ →+* A) =
        (ψ : HypAlg H →+* A ⧸ I).comp (Ideal.Quotient.mk (Ideal.span {H})) := by
      ext p <;> rfl
    rw [h2] at h1
    exact RingHom.Finite.of_comp_finite h1
  have : Module.Finite (HypAlg H) (A ⧸ I) := hfin
  obtain ⟨h, hhq, het⟩ := exists_etale_away_avoid (HypAlg H) (A ⧸ I) s hs hEt
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective h
  have het' : ((algebraMap (A ⧸ I) (Localization.Away (ψ (Ideal.Quotient.mk _ g)))).comp
      (ψ : HypAlg H →+* A ⧸ I)).Etale := by
    have := RingHom.etale_algebraMap.2 het
    rw [IsScalarTower.algebraMap_eq (HypAlg H) (A ⧸ I)
      (Localization.Away (algebraMap (HypAlg H) (A ⧸ I) (Ideal.Quotient.mk _ g)))] at this
    exact this
  have hval : ∀ x : AffPt A, ∀ hx : x (G H) = 0,
      liftPt I ⟨x, mem_zeroSet_rad G H hx⟩ (ψ (Ideal.Quotient.mk _ g)) = MvPolynomial.eval (coordMap G x) g :=
    fun x hx => by rw [hypBranch_mk, liftPt_mk]; exact apply_q_eq_eval G x g
  refine ⟨g, hhq, fun x hx hxg => ?_⟩
  let L : zeroSet I → AffPt (A ⧸ I) := (quotPtHomeo I).symm
  have hLc : Continuous L := (quotPtHomeo I).symm.continuous
  have hLeq : ∀ z, L z = liftPt I z := fun _ => rfl
  have hinv : ∀ z, (quotPtHomeo I) (L z) = z := (quotPtHomeo I).apply_symm_apply
  set x₀ : zeroSet I := ⟨x, mem_zeroSet_rad G H hx⟩
  obtain ⟨U, hU, hinjU⟩ := locInj_comap_away ψ _ het' (L x₀) (by rw [hLeq, hval x hx]; exact hxg)
  have hpre : L ⁻¹' U ∈ 𝓝 x₀ := hLc.continuousAt.preimage_mem_nhds hU
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype _ x₀ _).1 hpre
  refine ⟨W, hW, fun y hy y' hy' hy0 hy0' hyy => ?_⟩
  set z : zeroSet I := ⟨y, mem_zeroSet_rad G H hy0⟩
  set z' : zeroSet I := ⟨y', mem_zeroSet_rad G H hy0'⟩
  have hzU : L z ∈ U := hWU (show z.1 ∈ W from hy)
  have hzU' : L z' ∈ U := hWU (show z'.1 ∈ W from hy')
  have hc : AffPt.comap ψ (L z) = AffPt.comap ψ (L z') := by
    refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun i => ?_)
    show L z (ψ (Ideal.Quotient.mk _ (MvPolynomial.X i))) = L z' (ψ (Ideal.Quotient.mk _ (MvPolynomial.X i)))
    rw [hLeq, hLeq, hypBranch_mk, liftPt_mk, liftPt_mk]
    exact congrFun hyy i
  have := hinjU hzU hzU' hc
  have h2 := congrArg (quotPtHomeo I) this
  rw [hinv, hinv] at h2
  exact congrArg Subtype.val h2

/-- The minimal primes of `(H)` are pullbacks of minimal primes of `ℂ[x] ⧸ (H)`. -/
lemma minimalPrimes_hyp_finite (H : MvPolynomial (Fin n) ℂ) :
    (minimalPrimes (HypAlg H)).Finite := minimalPrimes.finite_of_isNoetherianRing _

lemma mem_of_mk_mem_minimal {H g : MvPolynomial (Fin n) ℂ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    (hP : P ∈ (Ideal.span {H}).minimalPrimes) :
    ∃ P' ∈ minimalPrimes (HypAlg H), (g ∈ P → Ideal.Quotient.mk _ g ∈ P') := by
  rw [Ideal.minimalPrimes_eq_comap] at hP
  obtain ⟨P', hP', rfl⟩ := hP
  exact ⟨P', hP', fun h => h⟩

/-- **Unconditionally: a separating polynomial off every component of `{H = 0}`.** -/
theorem branch_locInj_generic (G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin n) ℂ →+* A).Finite) {H : MvPolynomial (Fin n) ℂ} (hs : Squarefree H) :
    ∃ g : MvPolynomial (Fin n) ℂ, (∀ P ∈ (Ideal.span {H}).minimalPrimes, g ∉ P) ∧
      ∀ x : AffPt A, x (G H) = 0 → MvPolynomial.eval (coordMap G x) g ≠ 0 →
        ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ y' ∈ W, y (G H) = 0 → y' (G H) = 0 → coordMap G y = coordMap G y' → y = y' := by
  classical
  have : Fact (Squarefree H) := ⟨hs⟩
  let s := (minimalPrimes_hyp_finite H).toFinset
  have hsp : ∀ q ∈ s, q.IsPrime := fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1.1
  obtain ⟨g, hgs, hloc⟩ := branch_locInj_avoid G hG H s hsp fun Q hQ => by
    let _ := (hypBranch G H : HypAlg H →+* A ⧸ (Ideal.span {G H}).radical).toAlgebra
    have : Module.Finite (HypAlg H) (A ⧸ (Ideal.span {G H}).radical) := by
      have h1 : ((Ideal.Quotient.mk (Ideal.span {G H}).radical).comp (G : MvPolynomial (Fin n) ℂ →+* A)).Finite :=
        RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hG
      have h2 : (Ideal.Quotient.mk (Ideal.span {G H}).radical).comp (G : MvPolynomial (Fin n) ℂ →+* A) =
          (hypBranch G H : HypAlg H →+* A ⧸ (Ideal.span {G H}).radical).comp
            (Ideal.Quotient.mk (Ideal.span {H})) := by
        ext p <;> rfl
      rw [h2] at h1
      exact RingHom.Finite.of_comp_finite h1
    exact isEtaleAt_of_comap_minimal _ ((Set.Finite.mem_toFinset _).1 hQ) Q.asIdeal rfl
  refine ⟨g, fun P hP hgP => ?_, hloc⟩
  obtain ⟨P', hP', himp⟩ := mem_of_mk_mem_minimal (g := g) hP
  exact hgs P' ((Set.Finite.mem_toFinset _).2 hP') (himp hgP)

open CategoryTheory StableAdams.EtaleHomotopyType

variable {B : Type} [CommRing B] [Algebra ℂ B] {m : ℕ}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
