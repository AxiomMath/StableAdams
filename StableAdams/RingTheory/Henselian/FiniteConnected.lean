module

public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.FactorizationLift

@[expose] public section

/-!
# Finite algebras over henselian local rings (Artin 1971, Prop. 3.3, second half)

Let `R` be a henselian local ring and `T` a finite `R`-algebra with no idempotents other than
`0, 1`.

* `isLocalRing_of_finite`: `T` is local. `T ⧸ mT` is artinian with discrete spectrum, and its
  idempotents lift to `T` (`HenselianLocalRing.exists_isIdempotentElem_lift`), so it has one
  prime. Since `mT` lies in the Jacobson radical, units lift.
-/

noncomputable section

universe u

open Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

/-- Maximal ideals of integral algebras over a local ring contain `mT`. -/
lemma map_maximalIdeal_le {T : Type*} [CommRing T] [Algebra R T] [Algebra.IsIntegral R T]
    (M : Ideal T) [M.IsMaximal] : (maximalIdeal R).map (algebraMap R T) ≤ M := by
  rw [Ideal.map_le_iff_le_comap]
  have := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) M
  exact (IsLocalRing.eq_maximalIdeal this).ge

lemma map_maximalIdeal_le_jacobson {T : Type*} [CommRing T] [Algebra R T]
    [Algebra.IsIntegral R T] : (maximalIdeal R).map (algebraMap R T) ≤ Ideal.jacobson ⊥ :=
  le_sInf fun M ⟨_, hM⟩ => by have := hM; exact map_maximalIdeal_le M

/-- **Finite algebras without nontrivial idempotents over henselian local rings are local.** -/
theorem isLocalRing_of_finite {T : Type*} [CommRing T] [Nontrivial T] [Algebra R T]
    [Module.Finite R T] (hT : ∀ e : T, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing T := by
  have : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
  set J := (maximalIdeal R).map (algebraMap R T)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal T
  have hJM := map_maximalIdeal_le (R := R) M
  have hJ : J ≠ ⊤ := fun h => hM.ne_top (top_le_iff.mp (h ▸ hJM))
  have : Nontrivial (T ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : Module.Finite R (T ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R J).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (R ⧸ maximalIdeal R) (T ⧸ J) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) (T ⧸ J)
  have : IsArtinianRing (R ⧸ maximalIdeal R) := inferInstanceAs (IsArtinianRing (ResidueField R))
  have : IsArtinianRing (T ⧸ J) := IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (T ⧸ J)
  -- idempotents of `T ⧸ J` are trivial
  have hidem : ∀ ē : T ⧸ J, IsIdempotentElem ē → ē = 0 ∨ ē = 1 := fun ē hē => by
    obtain ⟨e, he, rfl⟩ := HenselianLocalRing.exists_isIdempotentElem_lift J le_rfl ē hē
    rcases hT e he with rfl | rfl
    · left; rw [map_zero]
    · right; rw [map_one]
  -- hence the (discrete) spectrum of `T ⧸ J` is a point
  have hsub : ∀ p q : PrimeSpectrum (T ⧸ J), p = q := fun p q => by
    obtain ⟨e, he, hpe⟩ := PrimeSpectrum.isClopen_iff.mp
      (isClopen_discrete ({p} : Set (PrimeSpectrum (T ⧸ J))))
    rcases hidem e he with rfl | rfl
    · have h := Set.mem_singleton p
      rw [hpe, PrimeSpectrum.basicOpen_zero] at h
      exact absurd h (by simp)
    · have h : q ∈ ((PrimeSpectrum.basicOpen (1 : T ⧸ J) : TopologicalSpace.Opens _) : Set _) := by
        rw [PrimeSpectrum.basicOpen_one]; trivial
      rw [← hpe] at h
      exact (Set.mem_singleton_iff.mp h).symm
  have : IsLocalRing (T ⧸ J) := by
    refine IsLocalRing.of_unique_max_ideal ?_
    obtain ⟨N, hN⟩ := Ideal.exists_maximal (T ⧸ J)
    refine ⟨N, hN, fun N' hN' => ?_⟩
    have := hsub ⟨N', hN'.isPrime⟩ ⟨N, hN.isPrime⟩
    exact congrArg PrimeSpectrum.asIdeal this
  have hjac := map_maximalIdeal_le_jacobson (R := R) (T := T)
  have hlift : ∀ a : T, IsUnit (Ideal.Quotient.mk J a) → IsUnit a := fun a ha => by
    obtain ⟨w, hw⟩ := ha.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    have h1 : a * b - 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, map_one, sub_self]
    have h2 : IsUnit ((a * b - 1) * 1 + 1) := (Ideal.mem_jacobson_bot.mp (hjac h1)) 1
    rw [mul_one, sub_add_cancel] at h2
    exact isUnit_of_mul_isUnit_left h2
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (Ideal.Quotient.mk J a) with h | h
  · exact Or.inl (hlift a h)
  · right; exact hlift _ (by rwa [map_sub, map_one])

/-- `x e = a e` propagates to polynomials in `x`. -/
lemma aeval_mul_eq_of_mul_eq {T B : Type*} [CommRing T] [CommRing B] [Algebra T B] {x e : B}
    {a : T} (h : x * e = algebraMap T B a * e) (q : T[X]) :
    aeval x q * e = algebraMap T B (q.eval a) * e := by
  have hpow : ∀ n : ℕ, x ^ n * e = algebraMap T B (a ^ n) * e := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, h, mul_left_comm, ih, ← mul_assoc, ← map_mul, ← pow_succ']
  rw [aeval_eq_sum_range, Finset.sum_mul, eval_eq_sum_range, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_assoc, hpow i, ← mul_assoc, ← map_mul]

/-- Polynomials with coefficients in `m` evaluate into `mC`. -/
lemma aeval_mem_map_of_map_eq_zero {T C : Type*} [CommRing T] [IsLocalRing T] [CommRing C]
    [Algebra T C] {q : T[X]} (hq : q.map (residue T) = 0) (z : C) :
    aeval z q ∈ (maximalIdeal T).map (algebraMap T C) := by
  rw [aeval_eq_sum_range]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
  rw [← residue_eq_zero_iff, ← coeff_map, hq, coeff_zero]

/-- **Finite local algebras over henselian local rings are henselian.** -/
theorem henselianLocalRing_of_finite {T : Type u} [CommRing T] [IsLocalRing T] [Algebra R T]
    [Module.Finite R T] : HenselianLocalRing T := by
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  classical
  have : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
  let res := residue T
  have hres : Function.Surjective res := residue_surjective
  let fb := f.map res
  have hfb : fb.IsRoot (res a₀) := by
    rw [IsRoot.def, eval_map_apply, residue_eq_zero_iff]; exact h₁
  let gb := fb /ₘ (X - C (res a₀))
  have hfg : (X - C (res a₀)) * gb = fb := mul_divByMonic_eq_iff_isRoot.mpr hfb
  have hgb : gb.eval (res a₀) ≠ 0 := by
    have hd := congrArg (fun p => eval (res a₀) (derivative p)) hfg
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    rw [hd, derivative_map, eval_map_apply]
    exact (h₂.map res).ne_zero
  have hcop : IsCoprime (X - C (res a₀)) gb :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun h => hgb (dvd_iff_isRoot.mp h)
  obtain ⟨αb, βb, hαβ⟩ := hcop
  obtain ⟨g, hg⟩ := map_surjective res hres gb
  obtain ⟨α, hα⟩ := map_surjective res hres αb
  obtain ⟨β, hβ⟩ := map_surjective res hres βb
  let δ := (X - C a₀) * g - f
  have hXa : (X - C a₀ : T[X]).map res = X - C (res a₀) := by
    rw [Polynomial.map_sub, map_X, map_C]
  have hδ : δ.map res = 0 := by
    change ((X - C a₀) * g - f).map res = 0
    rw [Polynomial.map_sub, Polynomial.map_mul, hXa, hg, hfg, sub_self]
  let ρ := α * (X - C a₀) + β * g - 1
  have hρ : ρ.map res = 0 := by
    change (α * (X - C a₀) + β * g - 1).map res = 0
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hXa, hα,
      hβ, hg, hαβ, Polynomial.map_one, sub_self]
  -- the algebra `T[ξ] = T[X]/(f)`
  let C' := AdjoinRoot f
  let ξ : C' := AdjoinRoot.root f
  let I := (maximalIdeal T).map (algebraMap T C')
  have hξ : aeval ξ f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have KM : ∀ q : T[X], q.map res = 0 → aeval ξ q ∈ I := fun q hq =>
    aeval_mem_map_of_map_eq_zero hq ξ
  let ε₀ := aeval ξ (β * g)
  have hε₀ : ε₀ * ε₀ - ε₀ ∈ I := by
    have key : (β * g) * (β * g) - β * g = -(α * β) * f + (-(α * β) * δ + β * g * ρ) := by
      simp only [δ, ρ]; ring
    have h1 : ε₀ * ε₀ - ε₀ = aeval ξ ((β * g) * (β * g) - β * g) := by rw [map_sub, map_mul]
    rw [h1, key, map_add, map_mul (aeval ξ) _ f, hξ, mul_zero, zero_add]
    refine KM _ ?_
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hδ, hρ, mul_zero, mul_zero,
      add_zero]
  have hξε₀ : (ξ - algebraMap T C' a₀) * ε₀ ∈ I := by
    have key : (X - C a₀) * (β * g) = β * f + β * δ := by simp only [δ]; ring
    have h1 : (ξ - algebraMap T C' a₀) * ε₀ = aeval ξ ((X - C a₀) * (β * g)) := by
      rw [map_mul, map_sub, aeval_X, aeval_C]
    rw [h1, key, map_add, map_mul (aeval ξ) β f, hξ, mul_zero, zero_add]
    refine KM _ ?_
    rw [Polynomial.map_mul, hδ, mul_zero]
  -- the residue point `ξ ↦ ā₀`
  have hψ0 : eval₂ res (res a₀) f = 0 := by rw [← eval_map]; exact hfb
  let ψ : C' →+* ResidueField T := AdjoinRoot.lift res (res a₀) hψ0
  have hψa : ∀ t : T, ψ (algebraMap T C' t) = res t := fun t => AdjoinRoot.lift_of hψ0
  have hψq : ∀ q : T[X], ψ (aeval ξ q) = (q.map res).eval (res a₀) := fun q => by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.lift_mk, eval_map]
  have hψI : I ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, RingHom.mem_ker, hψa, residue_eq_zero_iff]; exact ht
  have hψε₀ : ψ ε₀ = 1 := by
    rw [hψq, Polynomial.map_mul, hβ, hg, eval_mul]
    have := congrArg (eval (res a₀)) hαβ
    rwa [eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add,
      eval_one] at this
  -- lift the idempotent
  have : Module.Finite T C' := (AdjoinRoot.powerBasis' hf).finite
  have : Module.Finite R C' := Module.Finite.trans T C'
  have : Algebra.IsIntegral R C' := Algebra.IsIntegral.of_finite R C'
  have hIR : (maximalIdeal R).map (algebraMap R C') ≤ I := by
    rw [IsScalarTower.algebraMap_eq R T C', ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le (R := R) (maximalIdeal T))
  have hidem : IsIdempotentElem (Ideal.Quotient.mk I ε₀) := by
    change _ * _ = _
    rw [← map_mul, Ideal.Quotient.eq]; exact hε₀
  obtain ⟨e, he, hee⟩ := HenselianLocalRing.exists_isIdempotentElem_lift (R := R) I hIR _ hidem
  have heε : e - ε₀ ∈ I := Ideal.Quotient.eq.mp hee
  have hψe : ψ e = 1 := by
    have : ψ (e - ε₀) = 0 := hψI heε
    rwa [map_sub, hψε₀, sub_eq_zero] at this
  have hξe : (ξ - algebraMap T C' a₀) * e ∈ I := by
    have : (ξ - algebraMap T C' a₀) * e =
        (ξ - algebraMap T C' a₀) * ε₀ + (ξ - algebraMap T C' a₀) * (e - ε₀) := by ring
    rw [this]; exact I.add_mem hξε₀ (I.mul_mem_left _ heε)
  -- `t ↦ t • e` is injective
  have hinj : ∀ t : T, t • e = 0 → t = 0 := by
    intro t ht
    let pb := AdjoinRoot.powerBasis' hf
    by_contra htne
    have hcoord : ∀ i, t * pb.basis.repr e i = 0 := fun i => by
      have := congrArg (fun z => pb.basis.repr z i) ht
      simpa using this
    have hnu : ∀ i, pb.basis.repr e i ∈ maximalIdeal T := fun i => by
      by_contra hi
      exact htne ((IsLocalRing.notMem_maximalIdeal.mp hi).mul_left_eq_zero.mp (hcoord i))
    have heI : e ∈ I := by
      rw [← pb.basis.sum_repr e]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hnu i))
    have := hψI heI
    rw [RingHom.mem_ker, hψe] at this
    exact one_ne_zero this
  -- Nakayama: `C' e = T e`
  let μ : C' →ₗ[T] C' := LinearMap.mulRight T e
  let M := LinearMap.range μ
  let N := Submodule.span T {e}
  have hMfg : M.FG := by
    change (LinearMap.range μ).FG
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map μ
  have h3 : ∀ w ∈ I, w * e ∈ (maximalIdeal T) • M := fun w hw => by
    have hw' : w ∈ (maximalIdeal T) • (⊤ : Submodule T C') := by
      rw [Ideal.smul_top_eq_map]; exact hw
    have := Submodule.mem_map_of_mem (f := μ) hw'
    rw [Submodule.map_smul'', ← LinearMap.range_eq_map] at this
    exact this
  have hle : M ≤ N ⊔ (maximalIdeal T) • M := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
    have hq : aeval (Ideal.Quotient.mk I ξ) q * Ideal.Quotient.mk I e =
        algebraMap T (C' ⧸ I) (q.eval a₀) * Ideal.Quotient.mk I e := by
      refine aeval_mul_eq_of_mul_eq ?_ q
      rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← sub_mul]
      exact hξe
    have h1 : AdjoinRoot.mk f q * e - algebraMap T C' (q.eval a₀) * e ∈ I := by
      rw [← Ideal.Quotient.eq, map_mul, map_mul, ← AdjoinRoot.aeval_eq,
        ← Ideal.Quotient.mkₐ_eq_mk T, ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.mk_algebraMap]
      exact hq
    have hsplit : μ (AdjoinRoot.mk f q) = (q.eval a₀) • e +
        (AdjoinRoot.mk f q * e - algebraMap T C' (q.eval a₀) * e) * e := by
      change AdjoinRoot.mk f q * e = _
      rw [Algebra.smul_def, sub_mul, mul_assoc, he.eq, mul_assoc, he.eq]; ring
    rw [hsplit]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
      (h3 _ h1)
  have hMN := Submodule.le_of_le_smul_of_le_jacobson_bot hMfg
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hMN ⟨ξ, rfl⟩)
  have ha' : ξ * e = algebraMap T C' a * e := by
    rw [← Algebra.smul_def, ha]; rfl
  -- the root
  refine ⟨a, ?_, ?_⟩
  · have := aeval_mul_eq_of_mul_eq ha' f
    rw [hξ, zero_mul, ← Algebra.smul_def] at this
    exact hinj _ this.symm
  · have := congrArg ψ ha'
    rw [map_mul, map_mul, hψe, mul_one, mul_one, hψa] at this
    have hξψ : ψ ξ = res a₀ := AdjoinRoot.lift_root hψ0
    rw [hξψ] at this
    rw [← residue_eq_zero_iff, map_sub]
    change res a - res a₀ = 0
    rw [← this, sub_self]

open Component in
/-- **Finite algebras over quasi-acyclic rings are quasi-acyclic** (Artin 1971, Prop. 3.3; cited by
Hübner–Schmidt §6). Each component ring of `B` is a finite algebra without nontrivial
idempotents over a component ring of `A`. -/
theorem isQuasiAcyclic_of_finite {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] (hA : IsQuasiAcyclic A) : IsQuasiAcyclic B := by
  intro y
  let x : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) y
  have := hA x
  have hS : idemSubmonoid x ≤ (idemSubmonoid y).comap (algebraMap A B) :=
    fun e he => ⟨he.1.map _, he.2⟩
  let φ : CompRing x →+* CompRing y := IsLocalization.map _ (algebraMap A B) hS
  let : Algebra (CompRing x) (CompRing y) := φ.toAlgebra
  have hφ : φ.comp (algebraMap A (CompRing x)) = algebraMap A (CompRing y) := by
    rw [IsLocalization.map_comp hS, IsScalarTower.algebraMap_eq A B (CompRing y)]
  have : IsScalarTower A (CompRing x) (CompRing y) :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun hφ a).symm
  have : Module.Finite A (CompRing y) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom A B (CompRing y)).toLinearMap
      (algebraMap_surjective y)
  have : Module.Finite (CompRing x) (CompRing y) :=
    Module.Finite.of_restrictScalars_finite A (CompRing x) (CompRing y)
  have : IsLocalRing (CompRing y) :=
    isLocalRing_of_finite (R := CompRing x) fun e he => (isIdempotentElem_iff y).mp he
  exact henselianLocalRing_of_finite (R := CompRing x)

end StableAdams.EtaleHomotopyType
