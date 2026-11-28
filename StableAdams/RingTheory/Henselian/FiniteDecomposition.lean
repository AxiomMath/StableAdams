/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.IdempotentLiftFinite

@[expose] public section

/-!
# Finite algebras over henselian local rings are finite products of local rings

Let `R` be a henselian local ring with maximal ideal `𝔪` and residue field `k`, and let `B` be a finite
`R`-algebra.

* `map_maximalIdeal_le`: every maximal ideal of `B` contains `𝔪B`;
* **`exists_primitive_idempotent`**: for a maximal ideal `M` of `B` there is an idempotent `e ∉ M` lying in every
  other maximal ideal (the clopen point `M` of the Artinian fibre `B / 𝔪B`, lifted by
  `exists_idempotent_lift_finite`);
* `isLocalRing_quotient_one_sub`: then `B ⧸ (1 - e)` is local;
* **`exists_decomposition`**: there are complete orthogonal idempotents `e : Fin n → B` with every
  `B ⧸ (1 - e i)` local. The proof is by strong induction on `dim_k (k ⊗_R B)`.
-/

noncomputable section

open IsLocalRing TensorProduct

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section maximal

variable {R B : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]

/-- Maximal ideals of an integral algebra over a local ring contain `𝔪B`. -/
lemma map_maximalIdeal_le [Algebra.IsIntegral R B] (M : Ideal B) [M.IsMaximal] :
    Ideal.map (algebraMap R B) (maximalIdeal R) ≤ M := by
  rw [Ideal.map_le_iff_le_comap]
  have : (M.comap (algebraMap R B)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) M
  exact (eq_maximalIdeal this).ge

end maximal

section primitive

variable (R : Type) {B : Type} [CommRing R] [HenselianLocalRing R] [CommRing B] [Algebra R B]
  [Module.Finite R B]

include R in
/-- **Primitive idempotents at a maximal ideal.** -/
theorem exists_primitive_idempotent (M : Ideal B) [M.IsMaximal] :
    ∃ e : B, IsIdempotentElem e ∧ e ∉ M ∧ ∀ M' : Ideal B, M'.IsMaximal → M' ≠ M → e ∈ M' := by
  set I := Ideal.map (algebraMap R B) (maximalIdeal R) with hI
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have : Module.Finite R (B ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (R ⧸ maximalIdeal R) (B ⧸ I) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinianRing (B ⧸ I) := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (B ⧸ I)
  have hle : ∀ M' : Ideal B, M'.IsMaximal → I ≤ M' := fun M' _ => map_maximalIdeal_le M'
  have hprime : ∀ M' : Ideal B, M'.IsMaximal → (M'.map (Ideal.Quotient.mk I)).IsPrime := fun M' hM' =>
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle M' hM')
  let pt : ∀ M' : Ideal B, M'.IsMaximal → PrimeSpectrum (B ⧸ I) := fun M' hM' => ⟨_, hprime M' hM'⟩
  have hmem : ∀ (M' : Ideal B) (hM' : M'.IsMaximal) (x : B),
      Ideal.Quotient.mk I x ∈ (pt M' hM').asIdeal ↔ x ∈ M' := fun M' hM' x =>
    Ideal.mem_quotient_iff_mem (hle M' hM')
  have hcl : IsClopen ({pt M inferInstance} : Set (PrimeSpectrum (B ⧸ I))) := isClopen_discrete _
  obtain ⟨eb, heb, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hcl
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective eb
  have hc : c * c - c ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, heb.eq, sub_self]
  obtain ⟨e, he, hec⟩ := exists_idempotent_lift_finite c hc
  have hce : ∀ M' : Ideal B, M'.IsMaximal → (e ∈ M' ↔ c ∈ M') := fun M' hM' => by
    have h := hle M' hM' hec
    constructor
    · intro h'; simpa using M'.sub_mem h' h
    · intro h'; simpa using M'.add_mem h h'
  refine ⟨e, he, ?_, fun M' hM' hne => ?_⟩
  · rw [hce M inferInstance, ← hmem M inferInstance]
    have : pt M inferInstance ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I c) : Set _) := by
      rw [← hs]; rfl
    exact this
  · rw [hce M' hM', ← hmem M' hM']
    have hpt : pt M' hM' ∉ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I c) : Set _) := by
      rw [← hs, Set.mem_singleton_iff]
      intro heq
      apply hne
      ext x
      rw [← hmem M' hM' x, ← hmem M inferInstance x, heq]
    simpa [PrimeSpectrum.mem_basicOpen] using hpt

end primitive

section local_quotient

variable {B : Type} [CommRing B]

/-- **The quotient at a primitive idempotent is local.** -/
lemma isLocalRing_quotient_one_sub {e : B} (he : IsIdempotentElem e) (M : Ideal B) [hM : M.IsMaximal]
    (heM : e ∉ M) (hoth : ∀ M' : Ideal B, M'.IsMaximal → M' ≠ M → e ∈ M') :
    IsLocalRing (B ⧸ Ideal.span {1 - e}) := by
  have h1e : 1 - e ∈ M := by
    have : e * (1 - e) ∈ M := by rw [mul_sub, mul_one, he.eq, sub_self]; exact M.zero_mem
    exact (hM.isPrime.mem_or_mem this).resolve_left heM
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {1 - e})) ≤ M := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]; exact h1e
  refine IsLocalRing.of_unique_max_ideal ⟨M.map (Ideal.Quotient.mk _),
    hM.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker, fun Q hQ => ?_⟩
  have hQc : (Q.comap (Ideal.Quotient.mk (Ideal.span {1 - e}))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hne : e ∉ Q.comap (Ideal.Quotient.mk (Ideal.span {1 - e})) := by
    intro h
    have h2 : 1 - e ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {1 - e})) := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact Q.zero_mem
    exact hQc.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.add_mem _ h h2))
  have hcm : Q.comap (Ideal.Quotient.mk (Ideal.span {1 - e})) = M := by
    by_contra hc
    exact hne (hoth _ hQc hc)
  rw [← hcm, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

end local_quotient

section decomposition

variable {R : Type} [CommRing R] [HenselianLocalRing R]

omit [HenselianLocalRing R] in
lemma finite_quotient (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] (J : Ideal B) :
    Module.Finite R (B ⧸ J) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ R J).toLinearMap Ideal.Quotient.mk_surjective

/-- The splitting `dim_k (k ⊗ B) = dim_k (k ⊗ B/(1 - e)) + dim_k (k ⊗ B/(e))`. -/
lemma finrank_split (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] {e : B}
    (he : IsIdempotentElem e) :
    haveI := finite_quotient (R := R) B (Ideal.span {1 - e})
    haveI := finite_quotient (R := R) B (Ideal.span {e})
    Module.finrank (ResidueField R) (ResidueField R ⊗[R] B) =
      Module.finrank (ResidueField R) (ResidueField R ⊗[R] (B ⧸ Ideal.span {1 - e})) +
      Module.finrank (ResidueField R) (ResidueField R ⊗[R] (B ⧸ Ideal.span {e})) := by
  have := finite_quotient (R := R) B (Ideal.span {1 - e})
  have := finite_quotient (R := R) B (Ideal.span {e})
  let φ : B →ₐ[R] (B ⧸ Ideal.span {1 - e}) × (B ⧸ Ideal.span {e}) :=
    (Ideal.Quotient.mkₐ R _).prod (Ideal.Quotient.mkₐ R _)
  have hbij : Function.Bijective φ :=
    RingHom.prod_bijective_of_isIdempotentElem he.one_sub he (sub_add_cancel 1 e)
      (by rw [sub_mul, one_mul, he.eq, sub_self])
  let ψ := AlgEquiv.ofBijective φ hbij
  let L := (LinearEquiv.baseChange R (ResidueField R) _ _ ψ.toLinearEquiv).trans
    (TensorProduct.prodRight R (ResidueField R) (ResidueField R) _ _)
  rw [L.finrank_eq, Module.finrank_prod]

/-- **Decomposition of finite algebras over henselian local rings.** -/
theorem exists_decomposition_aux (n : ℕ) : ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B],
    Module.finrank (ResidueField R) (ResidueField R ⊗[R] B) = n →
    ∃ (m : ℕ) (e : Fin m → B), CompleteOrthogonalIdempotents e ∧
      ∀ i, IsLocalRing (B ⧸ Ideal.span {1 - e i}) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B _ _ _ hn
  by_cases hB : Subsingleton B
  · exact ⟨0, Fin.elim0, CompleteOrthogonalIdempotents.of_subsingleton, fun i => i.elim0⟩
  rw [not_subsingleton_iff_nontrivial] at hB
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  obtain ⟨e₀, he₀, he₀M, hoth⟩ := exists_primitive_idempotent R M
  have hloc₀ := isLocalRing_quotient_one_sub he₀ M he₀M hoth
  have := finite_quotient (R := R) B (Ideal.span {1 - e₀})
  have := finite_quotient (R := R) B (Ideal.span {e₀})
  have hsplit := finrank_split (R := R) B he₀
  have hpos : 0 < Module.finrank (ResidueField R) (ResidueField R ⊗[R] (B ⧸ Ideal.span {1 - e₀})) := by
    have : Nontrivial (ResidueField R ⊗[R] (B ⧸ Ideal.span {1 - e₀})) := by
      rw [← not_subsingleton_iff_nontrivial, IsLocalRing.subsingleton_tensorProduct,
        not_subsingleton_iff_nontrivial]
      infer_instance
    exact Module.finrank_pos
  obtain ⟨m, e', he', hloc'⟩ := ih _ (by omega) (B ⧸ Ideal.span {e₀}) rfl
  obtain ⟨e'', hcoi, heq⟩ := CompleteOrthogonalIdempotents.exists_eq_comp_of_ker_eq_span
    (Ideal.Quotient.mk (Ideal.span {e₀})) e₀ he₀ (Ideal.mk_ker) e' he'
    (fun i => Ideal.Quotient.mk_surjective (e' i))
  refine ⟨m + 1, (Option.rec e₀ e'' : Option (Fin m) → B) ∘ finSuccEquiv m,
    (CompleteOrthogonalIdempotents.equiv (finSuccEquiv m)).2 hcoi, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · have h0 : ((Option.rec e₀ e'' : Option (Fin m) → B) ∘ finSuccEquiv m) 0 = e₀ := by simp
    rw [h0]; exact hloc₀
  · have hs' : ((Option.rec e₀ e'' : Option (Fin m) → B) ∘ finSuccEquiv m) j.succ = e'' j := by simp
    rw [hs']
    have horth : e₀ * e'' j = 0 := hcoi.ortho (i := none) (j := some j) (by simp)
    have hle : Ideal.span {e₀} ≤ Ideal.span {1 - e'' j} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have : e₀ = e₀ * (1 - e'' j) := by rw [mul_sub, mul_one, horth, sub_zero]
      rw [SetLike.mem_coe, this]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hmap : (Ideal.span {1 - e'' j}).map (Ideal.Quotient.mk (Ideal.span {e₀})) =
        Ideal.span {1 - e' j} := by
      rw [Ideal.map_span, Set.image_singleton, map_sub, map_one, heq, Function.comp_apply]
    let E := DoubleQuot.quotQuotEquivQuotOfLE hle
    have : IsLocalRing ((B ⧸ Ideal.span {e₀}) ⧸ (Ideal.span {1 - e'' j}).map
        (Ideal.Quotient.mk (Ideal.span {e₀}))) := by
      rw [hmap]; exact hloc' j
    have : Nontrivial (B ⧸ Ideal.span {1 - e'' j}) := E.injective.nontrivial
    exact IsLocalRing.of_surjective' E.toRingHom E.surjective

/-- **Finite algebras over henselian local rings are finite products of local rings.** -/
theorem exists_decomposition (R : Type) [CommRing R] [HenselianLocalRing R] (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] :
    ∃ (m : ℕ) (e : Fin m → B), CompleteOrthogonalIdempotents e ∧
      ∀ i, IsLocalRing (B ⧸ Ideal.span {1 - e i}) :=
  exists_decomposition_aux (R := R) _ B rfl

end decomposition

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
