module

public import StableAdams.RingTheory.Henselian.Join.TensorProduct.ResidueField
public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.RingTheory.Etale.IndEtale.SubalgebraFlat
import StableAdams.RingTheory.Etale.IndEtale.Domain
import StableAdams.RingTheory.Etale.IndEtale.Flat
import StableAdams.RingTheory.Henselian.Join.TensorProduct.Image
import StableAdams.RingTheory.Henselian.Join.TensorProduct.PrimeQuotient
import StableAdams.RingTheory.Henselian.StrictHenselization.ResidueField
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# HS 6.4 over a normal domain, for domain factors

Let `A` be a normal domain and `H₁, H₂` henselian local domains, flat and ind-étale (finite-subset
image form) over `A`; `T = H₁ ⊗[A] H₂`.

* `isQuasiAcyclic_tensor_normal`: every component ring `CompRing x` of `T` is henselian local.
  The component ring is ind-étale, `A`-torsion-free and has no nontrivial idempotents, hence is a
  domain (`isDomain_of_isIndEtale`); its kernel is a prime of `T` over `(0)`; so `hs64_two` applies
  to `T ⧸ ker ≅ CompRing x`.  (No minimal-prime description of the component is assumed.)
* `tri_tensor_normal`: the HS 6.4 trichotomy at every maximal ideal of `T` (via a minimal prime
  below it, which lies over `(0)` by flatness).
-/

namespace StableAdams.HenselianJoin

open IsLocalRing StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.Component
open scoped TensorProduct

universe u

/-- The HS 6.4 trichotomy at a maximal ideal of `D₁ ⊗[A] D₂` (the displayed conclusion of
`StableAdams.EtaleHomotopyType.HS64Local`). -/
def Tri (A D₁ D₂ : Type u) [CommRing A] [CommRing D₁] [CommRing D₂] [Algebra A D₁] [Algebra A D₂]
    (m : Ideal (D₁ ⊗[A] D₂)) [m.IsMaximal] : Prop :=
  IsSepClosed m.ResidueField ∨
    SideSep (Algebra.TensorProduct.includeLeftRingHom (R := A)) m ∨
    SideSep (Algebra.TensorProduct.includeRight (R := A) (A := D₁)).toRingHom m

/-- Image-form ind-étaleness passes to quotients. -/
theorem IsIndEtale.of_surjective {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (h : IsIndEtale A B) (g : B →ₐ[A] C)
    (hg : Function.Surjective g) : IsIndEtale A C := by
  classical
  intro s
  choose pre hpre using fun c : C => hg c
  obtain ⟨E, _, _, hE, θ, hθ⟩ := h (s.image pre)
  refine ⟨E, inferInstance, inferInstance, hE, g.comp θ, fun c hc => ?_⟩
  obtain ⟨z, hz⟩ := hθ (Finset.mem_coe.2 (Finset.mem_image_of_mem pre hc))
  exact ⟨z, by change g (θ z) = c; rw [show θ z = pre c from hz, hpre]⟩

/-- Image-form ind-étaleness of a tensor product. -/
theorem IsIndEtale.tensor {A H₁ H₂ : Type u} [CommRing A] [CommRing H₁] [CommRing H₂]
    [Algebra A H₁] [Algebra A H₂] (h₁ : IsIndEtale A H₁) (h₂ : IsIndEtale A H₂) :
    IsIndEtale A (H₁ ⊗[A] H₂) := by
  classical
  have key : ∀ t : H₁ ⊗[A] H₂, ∃ (S₁ : Finset H₁) (S₂ : Finset H₂), t ∈ Algebra.adjoin A
      ((Algebra.TensorProduct.includeLeft : H₁ →ₐ[A] H₁ ⊗[A] H₂) '' S₁ ∪
        (Algebra.TensorProduct.includeRight : H₂ →ₐ[A] H₁ ⊗[A] H₂) '' S₂) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, ∅, Subalgebra.zero_mem _⟩
    | tmul a b =>
      refine ⟨{a}, {b}, ?_⟩
      have : a ⊗ₜ[A] b = (a ⊗ₜ[A] (1 : H₂)) * ((1 : H₁) ⊗ₜ[A] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [this]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨a, by simp, rfl⟩))
        (Algebra.subset_adjoin (Or.inr ⟨b, by simp, rfl⟩))
    | add x y hx hy =>
      obtain ⟨S₁, S₂, hS⟩ := hx
      obtain ⟨S₁', S₂', hS'⟩ := hy
      refine ⟨S₁ ∪ S₁', S₂ ∪ S₂', Subalgebra.add_mem _ ?_ ?_⟩
      · refine Algebra.adjoin_mono ?_ hS
        apply Set.union_subset_union <;> apply Set.image_mono <;> simp
      · refine Algebra.adjoin_mono ?_ hS'
        apply Set.union_subset_union <;> apply Set.image_mono <;> simp
  intro s
  choose S₁ S₂ hS using key
  obtain ⟨E₁, _, _, hE₁, θ₁, hθ₁⟩ := h₁ (s.biUnion S₁)
  obtain ⟨E₂, _, _, hE₂, θ₂, hθ₂⟩ := h₂ (s.biUnion S₂)
  haveI : Algebra.Etale A (E₁ ⊗[A] E₂) := Algebra.Etale.comp A E₁ _
  let Θ : E₁ ⊗[A] E₂ →ₐ[A] H₁ ⊗[A] H₂ := Algebra.TensorProduct.map θ₁ θ₂
  refine ⟨E₁ ⊗[A] E₂, inferInstance, inferInstance, inferInstance, Θ, fun t ht => ?_⟩
  have hle : Algebra.adjoin A
      ((Algebra.TensorProduct.includeLeft : H₁ →ₐ[A] H₁ ⊗[A] H₂) '' S₁ t ∪
        (Algebra.TensorProduct.includeRight : H₂ →ₐ[A] H₁ ⊗[A] H₂) '' S₂ t) ≤ Θ.range := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · obtain ⟨z, hz⟩ := hθ₁ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, ht, ha⟩))
      exact ⟨z ⊗ₜ 1, by
        change Algebra.TensorProduct.map θ₁ θ₂ (z ⊗ₜ 1) = _
        rw [Algebra.TensorProduct.map_tmul, map_one]
        change θ₁ z ⊗ₜ 1 = a ⊗ₜ 1
        rw [show θ₁ z = a from hz]⟩
    · obtain ⟨z, hz⟩ := hθ₂ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, ht, hb⟩))
      exact ⟨1 ⊗ₜ z, by
        change Algebra.TensorProduct.map θ₁ θ₂ (1 ⊗ₜ z) = _
        rw [Algebra.TensorProduct.map_tmul, map_one]
        change 1 ⊗ₜ θ₂ z = 1 ⊗ₜ b
        rw [show θ₂ z = b from hz]⟩
  exact hle (hS t)

section Normal

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  {H₁ H₂ : Type u} [CommRing H₁] [CommRing H₂] [IsDomain H₁] [IsDomain H₂] [Algebra A H₁]
  [Algebra A H₂] [HenselianLocalRing H₁] [HenselianLocalRing H₂] [Module.Flat A H₁]
  [Module.Flat A H₂] (h₁ : IsIndEtale A H₁) (h₂ : IsIndEtale A H₂)

include h₁ h₂ in
/-- **Quasi-acyclicity of the tensor product** over a normal domain. -/
theorem isQuasiAcyclic_tensor_normal : IsQuasiAcyclic (H₁ ⊗[A] H₂) := by
  intro x
  set T := H₁ ⊗[A] H₂
  set C := CompRing x
  let ρ : T →ₐ[A] C := IsScalarTower.toAlgHom A T C
  have hρ : Function.Surjective ρ := algebraMap_surjective x
  have hT : ∀ r : A, r ≠ 0 → ∀ t : T, algebraMap A T r * t = 0 → t = 0 :=
    torsionFree_of_flat (R := A)
  have htf : ∀ r : A, r ≠ 0 → ∀ c : C, algebraMap A C r * c = 0 → c = 0 := by
    intro r hr c hc
    obtain ⟨t, rfl⟩ := hρ c
    have : algebraMap T C (algebraMap A T r * t) = 0 := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]; exact hc
    obtain ⟨e, he, het⟩ := (algebraMap_eq_zero_iff x _).1 this
    have h0 : e * t = 0 := hT r hr _ (by rw [mul_left_comm]; exact het)
    change algebraMap T C t = 0
    rw [← one_mul (algebraMap T C t), ← algebraMap_eq_one x he, ← map_mul, h0, map_zero]
  have hdom : IsDomain C := isDomain_of_isIndEtale
    ((IsIndEtale.tensor h₁ h₂).of_surjective ρ hρ)
    (fun e he => (isIdempotentElem_iff x).1 he) htf
  set Q := RingHom.ker (algebraMap T C)
  haveI : Q.IsPrime := RingHom.ker_isPrime _
  have hQ : Q.comap (algebraMap A T) = ⊥ := by
    ext a
    simp only [Ideal.mem_comap, Ideal.mem_bot, Q, RingHom.mem_ker]
    refine ⟨fun ha => ?_, fun ha => by rw [ha, map_zero, map_zero]⟩
    by_contra ha0
    have := htf a ha0 1 (by rw [mul_one, IsScalarTower.algebraMap_apply A T C]; exact ha)
    exact one_ne_zero this
  obtain ⟨hTQ, -⟩ := hs64_two h₁ h₂ (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := H₁) (B := H₂))
    (Algebra.TensorProduct.includeRight (R := A) (A := H₁) (B := H₂))
    (tensor_includes_generate (R := A) H₁ H₂) Q hQ
  have e : (T ⧸ Q) ≃+* C :=
    RingHom.quotientKerEquivOfSurjective (f := algebraMap T C) (algebraMap_surjective x)
  exact @StableAdams.HenselianJoin.HenselianLocalRing.of_ringEquiv _ _ _ _ hTQ e

include h₁ h₂ in
/-- **The HS 6.4 trichotomy** at every maximal ideal, over a normal domain. -/
theorem tri_tensor_normal (m : Ideal (H₁ ⊗[A] H₂)) [m.IsMaximal] : Tri A H₁ H₂ m := by
  set T := H₁ ⊗[A] H₂
  obtain ⟨Q, hQmin, hQm⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal T) ≤ m)
  haveI : Q.IsPrime := hQmin.1.1
  have hQ : Q.comap (algebraMap A T) = ⊥ := comap_eq_bot_of_mem_minimalPrimes hQmin
  obtain ⟨hTQ, hcase⟩ := hs64_two h₁ h₂ (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := H₁) (B := H₂))
    (Algebra.TensorProduct.includeRight (R := A) (A := H₁) (B := H₂))
    (tensor_includes_generate (R := A) H₁ H₂) Q hQ
  letI := hTQ
  let π := Ideal.Quotient.mk Q
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  -- `m` is the contraction of the maximal ideal of `T ⧸ Q`
  have hm : (maximalIdeal (T ⧸ Q)).comap π = m := by
    have hle : m ≤ (maximalIdeal (T ⧸ Q)).comap π := by
      intro t ht
      rw [Ideal.mem_comap]
      refine le_maximalIdeal ?_ (Ideal.mem_map_of_mem π ht)
      intro htop
      have := congrArg (Ideal.comap π) htop
      rw [Ideal.comap_map_of_surjective π hπ, Ideal.comap_top] at this
      have hQ' : Ideal.comap π ⊥ ≤ m := by
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]; exact hQm
      exact (‹m.IsMaximal›.ne_top) (top_le_iff.1 (this ▸ sup_le le_rfl hQ'))
    exact ((‹m.IsMaximal›.eq_of_le
      (Ideal.comap_isMaximal_of_surjective π hπ).ne_top hle)).symm
  have hsideL : ∀ {H : Type u} [CommRing H] [Algebra A H] [HenselianLocalRing H]
      (f : H →ₐ[A] T), LocIntSep Q hTQ f → SideSep (f : H →+* T) m := by
    rintro H _ _ _ f ⟨-, hloc, hsep⟩
    have h1 := sideSep_of_local ((Ideal.Quotient.mk Q).comp (f : H →+* T)) hsep
    have h2 := (sideSep_transfer (f : H →+* T) ((Ideal.Quotient.mk Q).comp (f : H →+* T))
      (RingHom.id H) π Function.surjective_id hπ rfl (maximalIdeal (T ⧸ Q))).2 h1
    convert h2 using 2 <;> simp [hm]
  rcases hcase with hsc | hl | hr
  · left
    exact StrictHenselization.isSepClosed_of_ringEquiv ((residueEquivIdeal (T ⧸ Q)).trans
      (resEquivSurj π hπ m (maximalIdeal (T ⧸ Q)) hm.symm).symm)
  · exact Or.inr (Or.inl (hsideL _ hl))
  · exact Or.inr (Or.inr (hsideL _ hr))

end Normal

end StableAdams.HenselianJoin
