module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import StableAdams.RingTheory.Unibranch.FreeLattice
import StableAdams.RingTheory.Unibranch.DivisibilityLocalTensor
import StableAdams.RingTheory.UniqueFactorizationDomain.DenominatorAtPrimeElements
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From prime elements of `O` to a prime of `A`

Let `A`, `O` be UFDs, `O` flat over `A` with `A → O` injective, and `B` finite torsion-free over
`A`. Fix a prime `f` of `A`, `a ∈ A∖0` and `x ∈ O ⊗_A B`.

**`exists_smul_of_forall_primeO`**: suppose that for every prime `g` of `O` with `gO ∩ A ⊆ (f)`,
some `u ∉ (g)` has `u x ∈ a (O ⊗ B)`. Then some `σ ∈ A∖(f)` has `σ x ∈ a (O ⊗ B)`.

Take a free lattice `B₀ ⊆ B` with `σ₀ B ⊆ B₀` (`exists_free_lattice`). The coordinates of
`σ₀ x ∈ O ⊗ B₀ ≅ O^ι`, divided by `a`, are integral at all such `g`. By
`exists_mem_smul_of_forall_prime`, they are integral after inverting `A∖(f)`.
-/

noncomputable section

open TensorProduct Submodule

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {A B O : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [AddCommGroup B] [Module A B] [Module.Finite A B] [Module.IsTorsionFree A B]
  [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O] [Algebra A O] [Module.Flat A O]

set_option maxHeartbeats 1600000 in
/-- **Reduction from prime elements of `O` to the prime `f` of `A`.** -/
theorem exists_smul_of_forall_primeO (hinjO : Function.Injective (algebraMap A O)) {f : A}
    (hf : Prime f) {a : A} (ha : a ≠ 0) (x : O ⊗[A] B)
    (hg : ∀ g : O, Prime g → (∀ σ : A, ¬ f ∣ σ → ¬ g ∣ algebraMap A O σ) →
      ∃ u : O, ¬ g ∣ u ∧ ∃ t : O ⊗[A] B, u • x = algebraMap A O a • t) :
    ∃ σ : A, ¬ f ∣ σ ∧ ∃ t : O ⊗[A] B, σ • x = a • t := by
  classical
  obtain ⟨ι, _, b, σ₀, hσ₀, hli, hspan⟩ := exists_free_lattice (M := B) hf
  set B₀ := span A (Set.range b)
  let bb : Module.Basis ι A B₀ := Module.Basis.span hli
  let i₀ : B₀ →ₗ[A] B := B₀.subtype
  let j : B →ₗ[A] B₀ := LinearMap.codRestrict B₀ (σ₀ • LinearMap.id) fun y => hspan y
  have hij : ∀ y, i₀ (j y) = σ₀ • y := fun y => rfl
  let I0 := TensorProduct.AlgebraTensorModule.lTensor O O i₀
  let J := TensorProduct.AlgebraTensorModule.lTensor O O j
  have hI0 : Function.Injective I0 :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := O) i₀ B₀.injective_subtype
  have hIJ : ∀ z : O ⊗[A] B, I0 (J z) = σ₀ • z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul o y =>
      simp only [I0, J, TensorProduct.AlgebraTensorModule.lTensor_tmul, hij,
        TensorProduct.tmul_smul]
    | add z w hz hw => rw [map_add, map_add, hz, hw, smul_add]
  let bas := Algebra.TensorProduct.basis O bb
  set aO := algebraMap A O a
  have haO : aO ≠ 0 := (map_ne_zero_iff _ hinjO).2 ha
  set K := FractionRing O
  have haK : algebraMap O K aO ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 haO
  set S := Submonoid.map (algebraMap A O) (primeSub hf)
  set ξ := J x
  -- each coordinate becomes divisible by `a` after inverting `A ∖ (f)`
  have hcoord : ∀ k : ι, ∃ σ ∈ S, ∃ c : O, σ * bas.repr ξ k = aO * c := by
    intro k
    obtain ⟨σ, hσ, c, hc⟩ := exists_mem_smul_of_forall_prime (A := O) (K := K) S
      (algebraMap O K (bas.repr ξ k) / algebraMap O K aO) fun p hp hpS => by
        obtain ⟨u, hu, t, ht⟩ := hg p hp fun σ hσ hpσ => hpS _ ⟨σ, hσ, rfl⟩ hpσ
        refine ⟨u, bas.repr (J t) k, hu, ?_⟩
        have h1 : u • ξ = aO • J t := by
          simp only [ξ]; rw [← map_smul, ht, map_smul]
        have h2 := congrArg (fun z => bas.repr z k) h1
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
        rw [mul_div_assoc', div_eq_iff haK, ← map_mul, ← map_mul, h2, mul_comm]
    refine ⟨σ, hσ, c, IsFractionRing.injective O K ?_⟩
    rw [mul_div_assoc', div_eq_iff haK] at hc
    rw [map_mul, map_mul, hc, mul_comm]
  choose σk hσk ck hck using hcoord
  have hprod : (∏ k, σk k) ∈ S := Submonoid.prod_mem _ fun k _ => hσk k
  obtain ⟨σ', hσ', hσ'eq⟩ := hprod
  -- the divided element
  let ζ := bas.equivFun.symm fun k => (∏ k' ∈ Finset.univ.erase k, σk k') * ck k
  have hζ : (∏ k, σk k) • ξ = aO • ζ := by
    apply bas.equivFun.injective
    funext k
    simp only [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, ζ, LinearEquiv.apply_symm_apply,
      Module.Basis.equivFun_apply]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_assoc, hck k]
    ring
  refine ⟨σ' * σ₀, fun h => (hf.dvd_or_dvd h).elim hσ' hσ₀, I0 ζ, ?_⟩
  calc (σ' * σ₀) • x = σ' • I0 (J x) := by rw [hIJ, smul_smul]
    _ = (algebraMap A O σ') • I0 ξ := by rw [algebraMap_smul]
    _ = I0 ((∏ k, σk k) • ξ) := by rw [map_smul, hσ'eq]
    _ = a • I0 ζ := by rw [hζ, map_smul, algebraMap_smul]

end AnalyticNormal

end StableAdams.EtaleHomotopyType
