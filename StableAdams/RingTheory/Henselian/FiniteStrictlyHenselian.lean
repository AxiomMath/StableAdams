/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Etale.ComponentRing.EtaleAcyclic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.FiniteConnected
import StableAdams.RingTheory.Henselian.FactorizationLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite algebras over (strictly) henselian local rings

Let `R` be a henselian local ring and `B` a finite `R`-algebra.

* `finite_maximalSpectrum`: `B` has finitely many maximal ideals (they all contain `m_R B`, and
  `B ⧸ m_R B` is artinian);
* `splitIdem R M`, for `M` a maximal ideal of `B`: an idempotent with `e_M ∉ M` and `e_M ∈ N` for
  all maximal `N ≠ M` (Chinese remainder theorem modulo the Jacobson radical, then idempotent
  lifting `HenselianLocalRing.exists_isIdempotentElem_lift`);
* `completeOrthogonalIdempotents_splitIdem`: the `e_M` are complete orthogonal idempotents;
* each factor `B ⧸ (1 - e_M)` is local with maximal ideal over `M` (`isLocalRing_factor`) and
  finite over `R` (`finite_factor`);
* `isStrictlyHenselian_of_finite`: a finite local algebra over a strictly henselian local ring is
  strictly henselian; hence each factor `B ⧸ (1 - e_M)` is strictly henselian if `R` is
  (`isStrictlyHenselian_factor`).

This is the local algebra of the stalk formula for finite direct images,
`(f_* F)_ȳ ≅ ∏_{x̄ ↦ ȳ} F_x̄` (SGA 4 VIII 5.5): over the strict henselization of the base a finite
algebra splits into strictly henselian local factors.
-/

noncomputable section

universe u

open IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace Constructible

open Component

/-- An idempotent lying in every maximal ideal is zero. -/
lemma eq_zero_of_isIdempotentElem_of_forall_isMaximal {S : Type*} [CommRing S] {e : S}
    (he : IsIdempotentElem e) (h : ∀ M : Ideal S, M.IsMaximal → e ∈ M) : e = 0 := by
  have hj : e ∈ Ideal.jacobson (⊥ : Ideal S) := Ideal.mem_sInf.2 fun M ⟨_, hM⟩ => h M hM
  have hu : IsUnit (1 - e) := by
    simpa [sub_eq_add_neg, add_comm, mul_neg, mul_one] using (Ideal.mem_jacobson_bot.1 hj) (-1)
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  exact hu.mul_left_eq_zero.1 h0

/-- For an idempotent and a prime: `e ∉ P ↔ 1 - e ∈ P`. -/
lemma one_sub_mem_iff {S : Type*} [CommRing S] {e : S} (he : IsIdempotentElem e) (P : Ideal S)
    [P.IsPrime] : 1 - e ∈ P ↔ e ∉ P := by
  constructor
  · intro h h'
    exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one P).2 (by
      simpa using P.add_mem h h'))
  · intro h
    have h0 : e * (1 - e) ∈ P := by rw [mul_sub, mul_one, he.eq, sub_self]; exact P.zero_mem
    exact (Ideal.IsPrime.mem_or_mem ‹_› h0).resolve_left h

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]

section Henselian

variable [HenselianLocalRing R]

variable (R) in
include R in
/-- **Finite algebras over henselian local rings have finitely many maximal ideals.** -/
theorem finite_maximalSpectrum : Finite (MaximalSpectrum B) := by
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  set J := (maximalIdeal R).map (algebraMap R B)
  have : Module.Finite R (B ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R J).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (R ⧸ maximalIdeal R) (B ⧸ J) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) (B ⧸ J)
  have : IsArtinianRing (R ⧸ maximalIdeal R) := inferInstanceAs (IsArtinianRing (ResidueField R))
  have : IsArtinianRing (B ⧸ J) := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (B ⧸ J)
  refine Finite.of_surjective (fun P : MaximalSpectrum (B ⧸ J) =>
    (⟨P.asIdeal.comap (Ideal.Quotient.mk J),
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (H := P.isMaximal)⟩ :
        MaximalSpectrum B)) fun M => ?_
  have hJM : J ≤ M.asIdeal := by
    have := M.isMaximal; exact map_maximalIdeal_le (R := R) M.asIdeal
  have hc : (M.asIdeal.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = M.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hJM]
  have hmax : (M.asIdeal.map (Ideal.Quotient.mk J)).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      M.isMaximal).resolve_left fun h => M.isMaximal.ne_top ?_
    rw [← hc, h, Ideal.comap_top]
  exact ⟨⟨_, hmax⟩, MaximalSpectrum.ext hc⟩

variable (R) in
include R in
/-- **Splitting idempotents**: for each maximal ideal `M` of `B`, an idempotent `e ∉ M` lying in
every other maximal ideal. -/
theorem exists_splitIdem (M : MaximalSpectrum B) :
    ∃ e : B, IsIdempotentElem e ∧ e ∉ M.asIdeal ∧
      ∀ N : MaximalSpectrum B, N ≠ M → e ∈ N.asIdeal := by
  classical
  have := finite_maximalSpectrum (R := R) (B := B)
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have hcop : Pairwise (Function.onFun IsCoprime fun N : MaximalSpectrum B => N.asIdeal) :=
    fun N N' hne => by
      show IsCoprime N.asIdeal N'.asIdeal
      rw [Ideal.isCoprime_iff_sup_eq]
      exact N.isMaximal.coprime_of_ne N'.isMaximal fun h => hne (MaximalSpectrum.ext h)
  obtain ⟨x, hx⟩ := Ideal.quotientInfToPiQuotient_surj hcop
    (fun N => if N = M then 1 else 0)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hb : ∀ N : MaximalSpectrum B,
      Ideal.Quotient.mk N.asIdeal b = if N = M then 1 else 0 := fun N =>
    (Ideal.quotientInfToPiQuotient_mk' _ b N).symm.trans (congrFun hx N)
  have hbM : b - 1 ∈ M.asIdeal := by
    rw [← Ideal.Quotient.eq, map_one, hb M]; simp
  have hbN : ∀ N : MaximalSpectrum B, N ≠ M → b ∈ N.asIdeal := fun N hN => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hb N]; simp [hN]
  have hall : ∀ N : MaximalSpectrum B, b * b - b ∈ N.asIdeal := fun N => by
    by_cases hN : N = M
    · subst hN
      have : b * b - b = b * (b - 1) := by ring
      rw [this]; exact N.asIdeal.mul_mem_left _ hbM
    · exact N.asIdeal.sub_mem (N.asIdeal.mul_mem_left _ (hbN N hN)) (hbN N hN)
  let I : Ideal B := Ideal.jacobson ⊥
  have hmemI : ∀ z : B, z ∈ I ↔ ∀ N : MaximalSpectrum B, z ∈ N.asIdeal := fun z =>
    ⟨fun h N => Ideal.mem_sInf.1 h ⟨bot_le, N.isMaximal⟩,
      fun h => Ideal.mem_sInf.2 fun N ⟨_, hN⟩ => h ⟨N, hN⟩⟩
  have hidem : IsIdempotentElem (Ideal.Quotient.mk I b) := by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq, hmemI]; exact hall
  obtain ⟨e, he, hel⟩ := HenselianLocalRing.exists_isIdempotentElem_lift I
    (map_maximalIdeal_le_jacobson (R := R)) _ hidem
  have heb : ∀ N : MaximalSpectrum B, e - b ∈ N.asIdeal := (hmemI _).1 (Ideal.Quotient.eq.1 hel)
  refine ⟨e, he, fun heM => M.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 ?_), fun N hN => ?_⟩
  · have : (1 : B) = (e - (b - 1)) - (e - b) := by ring
    rw [this]
    exact M.asIdeal.sub_mem (M.asIdeal.sub_mem heM hbM) (heb M)
  · have : e = (e - b) + b := by ring
    rw [this]; exact N.asIdeal.add_mem (heb N) (hbN N hN)

variable (R) in
include R in
/-- The splitting idempotent of a maximal ideal. -/
def splitIdem (M : MaximalSpectrum B) : B := (exists_splitIdem (R := R) M).choose

lemma splitIdem_idem (M : MaximalSpectrum B) : IsIdempotentElem (splitIdem R M) :=
  (exists_splitIdem (R := R) M).choose_spec.1

lemma splitIdem_notMem (M : MaximalSpectrum B) : splitIdem R M ∉ M.asIdeal :=
  (exists_splitIdem (R := R) M).choose_spec.2.1

lemma splitIdem_mem {M N : MaximalSpectrum B} (h : N ≠ M) : splitIdem R M ∈ N.asIdeal :=
  (exists_splitIdem (R := R) M).choose_spec.2.2 N h

/-- **The splitting idempotents form a complete orthogonal family.** -/
theorem completeOrthogonalIdempotents_splitIdem [Fintype (MaximalSpectrum B)] :
    CompleteOrthogonalIdempotents (splitIdem R (B := B)) := by
  classical
  have hortho : OrthogonalIdempotents (splitIdem R (B := B)) := by
    refine ⟨splitIdem_idem, fun M M' hne => ?_⟩
    refine eq_zero_of_isIdempotentElem_of_forall_isMaximal
      ((splitIdem_idem M).mul (splitIdem_idem M')) fun N hN => ?_
    by_cases h : (⟨N, hN⟩ : MaximalSpectrum B) = M
    · subst h
      exact N.mul_mem_left _ (splitIdem_mem (R := R) (M := M') (N := ⟨N, hN⟩) hne)
    · exact N.mul_mem_right _ (splitIdem_mem (R := R) h)
  refine ⟨hortho, ?_⟩
  suffices h0 : (1 : B) - ∑ M : MaximalSpectrum B, splitIdem R M = 0 from (sub_eq_zero.1 h0).symm
  refine eq_zero_of_isIdempotentElem_of_forall_isMaximal hortho.isIdempotentElem_sum.one_sub
    fun N hN => ?_
  let N' : MaximalSpectrum B := ⟨N, hN⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N')]
  have h1 : 1 - splitIdem R N' ∈ N := (one_sub_mem_iff (splitIdem_idem N') N).2
    (splitIdem_notMem (R := R) N')
  have h2 : ∑ M ∈ Finset.univ.erase N', splitIdem R M ∈ N :=
    N.sum_mem fun M hM => splitIdem_mem (R := R) (Finset.ne_of_mem_erase hM).symm
  have : 1 - (splitIdem R N' + ∑ M ∈ Finset.univ.erase N', splitIdem R M) =
    (1 - splitIdem R N') - ∑ M ∈ Finset.univ.erase N', splitIdem R M := by ring
  rw [this]
  exact N.sub_mem h1 h2

/-- The maximal ideals of `B` containing `1 - e_M` reduce to `M`. -/
lemma eq_of_one_sub_splitIdem_mem {M N : MaximalSpectrum B}
    (h : 1 - splitIdem R M ∈ N.asIdeal) : N = M := by
  by_contra hne
  exact (one_sub_mem_iff (splitIdem_idem M) N.asIdeal).1 h (splitIdem_mem (R := R) hne)

/-- **Each factor is local**, with unique maximal ideal lying over `M`. -/
theorem isLocalRing_factor (M : MaximalSpectrum B) :
    IsLocalRing (B ⧸ Ideal.span {1 - splitIdem R M}) := by
  set K := Ideal.span {1 - splitIdem R M}
  have hKM : K ≤ M.asIdeal := (Ideal.span_singleton_le_iff_mem _).2
    ((one_sub_mem_iff (splitIdem_idem M) M.asIdeal).2 (splitIdem_notMem (R := R) M))
  have : Nontrivial (B ⧸ K) := Ideal.Quotient.nontrivial_iff.2 fun h =>
    M.isMaximal.ne_top (top_le_iff.1 (h ▸ hKM))
  have hcomap : ∀ P : Ideal (B ⧸ K), P.IsMaximal →
      P.comap (Ideal.Quotient.mk K) = M.asIdeal := fun P hP => by
    have hmax := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (H := hP)
    have hmem : 1 - splitIdem R M ∈ P.comap (Ideal.Quotient.mk K) := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact P.zero_mem
    exact congrArg MaximalSpectrum.asIdeal
      (eq_of_one_sub_splitIdem_mem (R := R) (N := ⟨_, hmax⟩) hmem)
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (B ⧸ K)
  refine IsLocalRing.of_unique_max_ideal ⟨P, hP, fun P' hP' => ?_⟩
  exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    ((hcomap P' hP').trans (hcomap P hP).symm)

lemma finite_factor (M : MaximalSpectrum B) :
    Module.Finite R (B ⧸ Ideal.span {1 - splitIdem R M}) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap Ideal.Quotient.mk_surjective

end Henselian

section Strict

variable (R) in
/-- **Finite local algebras over strictly henselian local rings are strictly henselian.** -/
theorem isStrictlyHenselian_of_finite [IsStrictlyHenselian R] {T : Type u} [CommRing T]
    [IsLocalRing T] [Algebra R T] [Module.Finite R T] : IsStrictlyHenselian T := by
  have : HenselianLocalRing T := henselianLocalRing_of_finite (R := R)
  have : Module.Finite R (ResidueField T) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom R T _).toLinearMap residue_surjective
  have : Algebra.IsIntegral R (ResidueField T) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField T) := Algebra.IsIntegral.isAlgebraic
  have : IsSepClosed (ResidueField R) := IsStrictlyHenselian.isSepClosed
  exact { isSepClosed := Algebra.IsAlgebraic.isSepClosed (F := ResidueField R) }

/-- **Each factor of a finite algebra over a strictly henselian ring is strictly henselian.** -/
theorem isStrictlyHenselian_factor [IsStrictlyHenselian R] (M : MaximalSpectrum B) :
    IsStrictlyHenselian (B ⧸ Ideal.span {1 - splitIdem R M}) := by
  have := isLocalRing_factor (R := R) M
  have := finite_factor (R := R) M
  exact isStrictlyHenselian_of_finite R

end Strict

end Constructible

end StableAdams.EtaleHomotopyType
