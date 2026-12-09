module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Unibranch.DivisibilityLocal
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Divisibility in `O ⊗_A B` is local at the primes of `A`

Let `A` be a UFD over `ℂ`, `B` an integrally closed domain finite and torsion-free over `A`, and
`O` a flat `A`-algebra.

**`exists_eq_smul_tensor_of_local`**: for `a ∈ A∖0` and `x ∈ O ⊗_A B`, suppose that for every
prime `f ∣ a` some `σ ∉ (f)` has `σ x ∈ a (O ⊗ B)`. Then `x ∈ a (O ⊗ B)`.

`B / aB` embeds into the product of its localizations at the prime factors of `a`
(`exists_eq_smul_of_local`). Flat base change keeps this injective, and `σ` acts invertibly on
`O ⊗ (B/aB)_(f)`.
-/

noncomputable section

open TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

/-- The elements not divisible by a prime. -/
def primeSub {A : Type*} [CommRing A] {f : A} (hf : Prime f) : Submonoid A where
  carrier := {σ | ¬ f ∣ σ}
  mul_mem' ha hb h := (hf.dvd_or_dvd h).elim ha hb
  one_mem' h := hf.not_isUnit (isUnit_of_dvd_one h)

/-- `lsmul` after base change is scalar multiplication. -/
lemma lTensor_lsmul {A M O : Type*} [CommRing A] [AddCommGroup M] [Module A M] [CommRing O]
    [Algebra A O] (a : A) (z : O ⊗[A] M) : (LinearMap.lsmul A M a).lTensor O z = a • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul o m => simp [TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

attribute [local instance] FractionRing.liftAlgebra

variable {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]
  [UniqueFactorizationMonoid A]
  [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Module.Finite A B] [FaithfulSMul A B] [IsIntegrallyClosed B]
  {O : Type} [CommRing O] [Algebra A O] [Module.Flat A O]

set_option maxHeartbeats 1600000 in
/-- **Divisibility by `a` in `O ⊗_A B` is local at the primes dividing `a`.** -/
theorem exists_eq_smul_tensor_of_local {a : A} (ha : a ≠ 0) (x : O ⊗[A] B)
    (hloc : ∀ f : A, Prime f → f ∣ a → ∃ σ : A, ¬ f ∣ σ ∧ ∃ t : O ⊗[A] B, σ • x = a • t) :
    ∃ t : O ⊗[A] B, x = a • t := by
  classical
  set R := LinearMap.range (LinearMap.lsmul A B a)
  set π : B →ₗ[A] B ⧸ R := R.mkQ
  let ι := {f // f ∈ (UniqueFactorizationMonoid.factors a).toFinset}
  have hιp : ∀ i : ι, Prime (i : A) := fun i =>
    UniqueFactorizationMonoid.prime_of_factor _ (Multiset.mem_toFinset.1 i.2)
  let S : ι → Submonoid A := fun i => primeSub (hιp i)
  let mk : ∀ i : ι, (B ⧸ R) →ₗ[A] LocalizedModule (S i) (B ⧸ R) := fun i =>
    LocalizedModule.mkLinearMap (S i) (B ⧸ R)
  let Ψ : (B ⧸ R) →ₗ[A] (∀ i : ι, LocalizedModule (S i) (B ⧸ R)) := LinearMap.pi mk
  -- `B / aB` embeds into its localizations
  have hΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun n hn => ?_
    obtain ⟨b, rfl⟩ := R.mkQ_surjective n
    have hloc' : ∀ f : A, Prime f → f ∣ a → ∃ σ : A, ¬ f ∣ σ ∧ ∃ b' : B, σ • b = a • b' := by
      intro f hf hfa
      obtain ⟨q, hq, hfq⟩ :=
        UniqueFactorizationMonoid.exists_mem_factors_of_dvd ha hf.irreducible hfa
      let i : ι := ⟨q, Multiset.mem_toFinset.2 hq⟩
      have h0 : mk i (R.mkQ b) = mk i 0 := by
        rw [map_zero]
        exact congrFun hn i
      obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S i) (f := mk i) h0
      have h1 : R.mkQ ((c : A) • b) = 0 := by
        rw [map_smul]
        simpa [Submonoid.smul_def] using hc
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      obtain ⟨b', hb'⟩ := LinearMap.mem_range.1 h1
      refine ⟨c, fun h => c.2 (hfq.dvd_iff_dvd_left.1 h), b', ?_⟩
      rw [← hb']
      rfl
    obtain ⟨b', rfl⟩ := exists_eq_smul_of_local ha b hloc'
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2 ⟨b', rfl⟩)
  have hΨO := Module.Flat.lTensor_preserves_injective_linearMap (M := O) Ψ hΨ
  set xb := π.lTensor O x
  -- `a` kills `O ⊗ B/aB`
  have haN : ∀ z : O ⊗[A] (B ⧸ R), a • z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero]
    | tmul o n =>
      obtain ⟨b, rfl⟩ := R.mkQ_surjective n
      rw [← TensorProduct.tmul_smul, ← map_smul]
      rw [show R.mkQ (a • b) = 0 from (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2 ⟨b, rfl⟩),
        TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  -- each component vanishes
  have hcomp : ∀ (i : ι) (z : O ⊗[A] (B ⧸ R)),
      (TensorProduct.piRight A A O _ (Ψ.lTensor O z)) i = (mk i).lTensor O z := by
    intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul o n => simp [Ψ, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]
  have hyi : ∀ i : ι, (mk i).lTensor O xb = 0 := by
    intro i
    have hia : (i : A) ∣ a := UniqueFactorizationMonoid.dvd_of_mem_factors
      (Multiset.mem_toFinset.1 i.2)
    obtain ⟨σ, hσ, t, ht⟩ := hloc i (hιp i) hia
    have h1 : σ • xb = 0 := by
      simp only [xb]
      rw [← map_smul, ht, map_smul, haN]
    have hu : IsUnit (algebraMap A (Module.End A (O ⊗[A] LocalizedModule (S i) (B ⧸ R))) σ) := by
      have := (IsLocalizedModule.map_units (S := S i) (mk i) ⟨σ, hσ⟩).map
        (Module.End.lTensorAlgHom A (LocalizedModule (S i) (B ⧸ R)) O)
      rwa [AlgHom.commutes] at this
    have hinj := ((Module.End.isUnit_iff _).1 hu).1
    apply hinj
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_zero, ← map_smul, h1,
      map_zero]
  have hxb : xb = 0 := by
    apply hΨO
    rw [map_zero]
    apply (TensorProduct.piRight A A O _).injective
    funext i
    rw [hcomp, hyi, map_zero, Pi.zero_apply]
  -- exactness
  have hex : Function.Exact (LinearMap.lsmul A B a) π := by
    intro b
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨t, ht⟩ := (lTensor_exact O hex R.mkQ_surjective x).1 hxb
  exact ⟨t, by rw [← ht, lTensor_lsmul]⟩

end AnalyticNormal

end StableAdams.EtaleHomotopyType
