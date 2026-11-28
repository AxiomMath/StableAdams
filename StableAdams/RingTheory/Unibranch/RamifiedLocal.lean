module

public import StableAdams.RingTheory.Unibranch.IdempotentOfRamifiedLocal
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import StableAdams.RingTheory.UniqueFactorizationDomain.AtPrimeDiscreteValuationRing
import StableAdams.RingTheory.Unibranch.RamifiedLocalLemmas
import StableAdams.RingTheory.Unibranch.ResidueFieldReduced
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ramified local case

Let `A` be a UFD with residue fields of characteristic zero, and `B` an integrally closed
Noetherian domain, finite and torsion-free over `A`. Let `S` be a DVR that is a flat `A`-algebra,
and `f` a prime of `A` with `f S = 𝔪_S` (the base change is unramified).

**`exists_mem_of_liesOver`**: for a prime `𝔓` of `B` over `(f)` and `x ∈ S ⊗_A B` with
`x² = a x` (`a ∈ A∖0`), some `β ∈ B∖𝔓` has `β x ∈ a (S ⊗ B)`.

In `E = S ⊗_A B_𝔓`, `a = ϖ^m v` for a uniformizer `ϖ` and a unit `v`. The element `1 ⊗ ϖ` is a
nonzerodivisor (flatness), and `E/(1 ⊗ ϖ) = S ⊗_A κ(𝔓)` embeds into `κ_S ⊗_A κ(𝔓)` (since `f`
generates `𝔪_S` and kills `κ(𝔓)`), which is reduced (`isReduced_tensor_residueField`).
`mem_span_pow_of_mul_self_eq` gives `x ∈ (ϖ^m) = (a)` in `E`; then clear denominators.
-/

noncomputable section

open TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {A B S : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Algebra ℚ A]
  [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B] [Algebra A B]
  [Algebra.IsIntegral A B] [Algebra.FiniteType A B]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra A S] [Module.Flat A S]

set_option maxHeartbeats 3200000 in
/-- **The ramified local case at a prime of `B`.** -/
theorem exists_mem_of_liesOver (hinjB : Function.Injective (algebraMap A B)) {f : A}
    (hf : Prime f) (hfS : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap A S f})
    (𝔓 : Ideal B) [𝔓.IsPrime] (h𝔓 : 𝔓.under A = Ideal.span {f}) {a : A} (ha : a ≠ 0)
    (x : S ⊗[A] B) (hx : x * x = a • x) :
    ∃ β : B, β ∉ 𝔓 ∧ ∃ y : S ⊗[A] B,
      Algebra.TensorProduct.includeRight (R := A) (A := S) β * x = a • y := by
  classical
  set D := Localization.AtPrime 𝔓
  haveI := isDiscreteValuationRing_of_under_eq hinjB hf 𝔓 h𝔓
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hBD : Function.Injective (algebraMap B D) :=
    IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors 𝔓)
  have haD : algebraMap A D a ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A B D]
    exact (map_ne_zero_iff _ hBD).2 ((map_ne_zero_iff _ hinjB).2 ha)
  obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible haD hϖ
  -- the map `S ⊗ B → S ⊗ D`
  let κD : B →ₐ[A] D := IsScalarTower.toAlgHom A B D
  let Φ : S ⊗[A] B →ₐ[A] S ⊗[A] D := Algebra.TensorProduct.map (AlgHom.id A S) κD
  have hΦ : Function.Injective Φ := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S) κD.toLinearMap hBD
    convert h using 1
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s b => rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  set xE := Φ x
  set π : S ⊗[A] D := (1 : S) ⊗ₜ[A] ϖ
  set uE : S ⊗[A] D := (1 : S) ⊗ₜ[A] ((v⁻¹ : Dˣ) : D)
  have h3 : algebraMap A D a = ϖ ^ m * ((v⁻¹ : Dˣ) : D) := by
    rw [← hv, mul_assoc, Units.mul_inv, mul_one]
  have hsm : ∀ z : S ⊗[A] D, a • z = ((1 : S) ⊗ₜ[A] algebraMap A D a) * z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def, TensorProduct.tmul_smul]
    | add y z hy hz => rw [smul_add, hy, hz, mul_add]
  have hxE : xE * xE = π ^ m * uE * xE := by
    have h1 : xE * xE = a • xE := by simp only [xE]; rw [← map_mul, hx, map_smul]
    rw [h1, hsm, h3]
    congr 1
    simp only [π, uE]
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have heqπ : ∀ y : S ⊗[A] D, (LinearMap.mulLeft A ϖ).lTensor S y = π * y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s d => simp [π, Algebra.TensorProduct.tmul_mul_tmul]
    | add y z hy hz => rw [map_add, hy, hz, mul_add]
  have hπ : ∀ y : S ⊗[A] D, π * y = 0 → y = 0 := by
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      (LinearMap.mulLeft A ϖ) (mul_right_injective₀ hϖ.ne_zero)
    intro y hy
    apply hinj
    rw [heqπ, hy, map_zero]
  have hred : ∀ z : S ⊗[A] D, z * z ∈ Ideal.span {π} → z ∈ Ideal.span {π} := by
    let κ := IsLocalRing.ResidueField D
    let res : D →ₐ[A] κ := IsScalarTower.toAlgHom A D κ
    let ψ : S ⊗[A] D →ₐ[A] S ⊗[A] κ := Algebra.TensorProduct.map (AlgHom.id A S) res
    have hex : Function.Exact (LinearMap.mulLeft A ϖ) res.toLinearMap := by
      intro d
      change IsLocalRing.residue D d = 0 ↔ _
      rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton']
      simp [mul_comm]
    have hsurj : Function.Surjective res.toLinearMap := IsLocalRing.residue_surjective
    have hexT := lTensor_exact S hex hsurj
    have hψeq : ∀ z, ψ z = res.toLinearMap.lTensor S z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s d => rfl
      | add z w hz hw => rw [map_add, map_add, hz, hw]
    have hker : ∀ z, ψ z = 0 → z ∈ Ideal.span {π} := by
      intro z hz
      rw [hψeq] at hz
      obtain ⟨y, hy⟩ := (hexT z).1 hz
      rw [heqπ] at hy
      exact Ideal.mem_span_singleton'.2 ⟨y, by rw [mul_comm]; exact hy⟩
    -- `f` kills `κ`
    have hfκ : algebraMap A κ f = 0 := by
      rw [IsScalarTower.algebraMap_apply A D κ, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff, IsScalarTower.algebraMap_apply A B D,
        ← Localization.AtPrime.map_eq_maximalIdeal]
      refine Ideal.mem_map_of_mem _ ?_
      have : f ∈ 𝔓.under A := by rw [h𝔓]; exact Ideal.mem_span_singleton_self f
      exact this
    -- `S ⊗ κ ↪ F ⊗ κ`
    let F := IsLocalRing.ResidueField S
    let ρ : S ⊗[A] κ →ₐ[A] F ⊗[A] κ :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S F) (AlgHom.id A κ)
    have hρ : ∀ w, ρ w = 0 → w = 0 := by
      let ι : (IsLocalRing.maximalIdeal S).restrictScalars A →ₗ[A] S :=
        ((IsLocalRing.maximalIdeal S).restrictScalars A).subtype
      let resS : S →ₗ[A] F := (IsScalarTower.toAlgHom A S F).toLinearMap
      have hexS : Function.Exact ι resS := by
        intro s
        change IsLocalRing.residue S s = 0 ↔ _
        rw [IsLocalRing.residue_eq_zero_iff]
        exact ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩
      have hexT' := rTensor_exact κ hexS IsLocalRing.residue_surjective
      have hρeq : ∀ w, ρ w = resS.rTensor κ w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul s k => rfl
        | add z w hz hw => rw [map_add, map_add, hz, hw]
      have hι0 : ∀ w, ι.rTensor κ w = 0 := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul m k =>
          rw [LinearMap.rTensor_tmul]
          have hm : (m : S) ∈ Ideal.span {algebraMap A S f} := hfS ▸ m.2
          obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.1 hm
          change (m : S) ⊗ₜ[A] k = 0
          rw [← hs', mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def,
            hfκ, zero_mul, TensorProduct.tmul_zero]
        | add z w hz hw => rw [map_add, hz, hw, add_zero]
      intro w hw
      rw [hρeq] at hw
      obtain ⟨w', rfl⟩ := (hexT' w).1 hw
      exact hι0 w'
    have hFred : IsReduced (F ⊗[A] 𝔓.ResidueField) := isReduced_tensor_residueField 𝔓 F
    intro z hz
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hz
    have hψπ : ψ π = 0 := by
      change (1 : S) ⊗ₜ[A] res ϖ = 0
      have : res ϖ = 0 := by
        change IsLocalRing.residue D ϖ = 0
        rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq]
        exact Ideal.mem_span_singleton_self ϖ
      rw [this, TensorProduct.tmul_zero]
    have h1 : ρ (ψ z) * ρ (ψ z) = 0 := by
      rw [← map_mul, ← map_mul, ← hy, map_mul, hψπ, mul_zero, map_zero]
    have h2 : ρ (ψ z) = 0 :=
      IsReduced.eq_zero _ ⟨2, by rw [pow_two]; exact h1⟩
    exact hker z (hρ _ h2)
  obtain ⟨y₀, hy₀⟩ := Ideal.mem_span_singleton.1 (mem_span_pow_of_mul_self_eq hπ hred m xE hxE)
  -- `xE = a • yE`
  set yE : S ⊗[A] D := ((1 : S) ⊗ₜ[A] (v : D)) * y₀
  have hyE : xE = a • yE := by
    rw [hy₀, hsm]
    simp only [yE, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hv, π]
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  -- clear denominators
  have hΦr : ∀ β : B, Φ (Algebra.TensorProduct.includeRight β) = (1 : S) ⊗ₜ[A] algebraMap B D β :=
    fun β => rfl
  have hclear : ∀ z : S ⊗[A] D, ∃ β : B, β ∉ 𝔓 ∧ ∃ c : S ⊗[A] B,
      ((1 : S) ⊗ₜ[A] algebraMap B D β) * z = Φ c := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance)
        ((Ideal.eq_top_iff_one _).2 h), 0, by simp⟩
    | tmul s d =>
      obtain ⟨⟨b, σ⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl d
      refine ⟨σ, σ.2, s ⊗ₜ[A] b, ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, IsLocalization.mk'_spec]
      rfl
    | add z w hz hw =>
      obtain ⟨β₁, hβ₁, c₁, hc₁⟩ := hz
      obtain ⟨β₂, hβ₂, c₂, hc₂⟩ := hw
      refine ⟨β₁ * β₂, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hβ₁ hβ₂,
        Algebra.TensorProduct.includeRight β₂ * c₁ + Algebra.TensorProduct.includeRight β₁ * c₂, ?_⟩
      rw [show Φ (Algebra.TensorProduct.includeRight β₂ * c₁ +
          Algebra.TensorProduct.includeRight β₁ * c₂) = ((1 : S) ⊗ₜ[A] algebraMap B D β₂) * Φ c₁ +
          ((1 : S) ⊗ₜ[A] algebraMap B D β₁) * Φ c₂ by rw [map_add, map_mul, map_mul, hΦr, hΦr],
        ← hc₁, ← hc₂, map_mul, show (1 : S) ⊗ₜ[A] (algebraMap B D β₁ * algebraMap B D β₂) =
          ((1 : S) ⊗ₜ[A] algebraMap B D β₁) * ((1 : S) ⊗ₜ[A] algebraMap B D β₂) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
      ring
  obtain ⟨β, hβ, c, hc⟩ := hclear yE
  refine ⟨β, hβ, c, hΦ ?_⟩
  rw [map_mul, map_smul, ← hc, hΦr]
  change ((1 : S) ⊗ₜ[A] algebraMap B D β) * xE = _
  rw [hyE, mul_smul_comm]

set_option maxHeartbeats 3200000 in
/-- **The ramified local case holds when primes of `A` stay squarefree in `O`.** -/
theorem ramifiedLocal_of_squarefree {O : Type} [CommRing O] [IsDomain O]
    [UniqueFactorizationMonoid O] [Algebra A O] [Module.Flat A O]
    (hinjB : Function.Injective (algebraMap A B))
    (hsq : ∀ f : A, Prime f → Squarefree (algebraMap A O f)) : RamifiedLocal A B O := by
  intro f hf g hg hgf hle a ha x hx
  classical
  haveI hgP : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).2 hg
  set S := Localization.AtPrime (Ideal.span {g})
  haveI : IsDiscreteValuationRing S := isDiscreteValuationRing_atPrime hg
  haveI : Module.Flat O S := IsLocalization.flat S (Ideal.span {g}).primeCompl
  haveI : Module.Flat A S := Module.Flat.trans A O S
  have hmemC : ∀ o : O, o ∈ (Ideal.span {g}).primeCompl ↔ ¬ g ∣ o := fun o => by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
  have hunitO : ∀ o : O, ¬ g ∣ o → IsUnit (algebraMap O S o) := fun o ho =>
    (IsLocalization.AtPrime.isUnit_to_map_iff S (Ideal.span {g}) o).2 ((hmemC o).2 ho)
  have hunitA : ∀ σ : A, ¬ f ∣ σ → IsUnit (algebraMap A S σ) := fun σ hσ => by
    rw [IsScalarTower.algebraMap_apply A O S]; exact hunitO _ (hle σ hσ)
  obtain ⟨w, hw⟩ := hgf
  have hgw : ¬ g ∣ w := by
    rintro ⟨w', rfl⟩
    exact hg.not_isUnit (hsq f hf g ⟨w', by rw [hw]; ring⟩)
  have hwu := hunitO w hgw
  have hgS : algebraMap O S g ∈ IsLocalRing.maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self g)
  have hfS' : algebraMap A S f = algebraMap O S g * algebraMap O S w := by
    rw [IsScalarTower.algebraMap_apply A O S, hw, map_mul]
  have hfS : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap A S f} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, hfS',
      Ideal.span_singleton_mul_right_unit hwu]
  have hfmax : algebraMap A S f ∈ IsLocalRing.maximalIdeal S := by
    rw [hfS]; exact Ideal.mem_span_singleton_self _
  -- the image in `S ⊗ B`
  let ι : O ⊗[A] B →ₐ[A] S ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A O S) (AlgHom.id A B)
  set xC := ι x
  have hxC : xC * xC = a • xC := by simp only [xC]; rw [← map_mul, hx, map_smul]
  have hincl : ∀ σ : A, Algebra.TensorProduct.includeRight (R := A) (A := S) (algebraMap A B σ) =
      algebraMap S (S ⊗[A] B) (algebraMap A S σ) := fun σ => by
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.algebraMap_apply,
      ← Algebra.TensorProduct.algebraMap_apply']
    rfl
  have hsmC : ∀ z : S ⊗[A] B, a • z = algebraMap A (S ⊗[A] B) a * z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s b =>
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ← Algebra.smul_def, TensorProduct.smul_tmul']
    | add y z hy hz => rw [smul_add, hy, hz, mul_add]
  -- Step 1: `xC ∈ a (S ⊗ B)`
  have hstep1 : ∃ y : S ⊗[A] B, xC = a • y := by
    let J : Ideal (S ⊗[A] B) := (Ideal.span {algebraMap A (S ⊗[A] B) a}).colon {xC}
    have hJ : ∀ c, c ∈ J ↔ c * xC ∈ Ideal.span {algebraMap A (S ⊗[A] B) a} := fun c => by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hJtop : J = ⊤ := by
      by_contra hne
      obtain ⟨𝔫, h𝔫, hJ𝔫⟩ := Ideal.exists_le_maximal J hne
      set 𝔓 := 𝔫.comap (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := B))
      haveI : 𝔓.IsPrime := Ideal.comap_isPrime _ _
      have hcomap : 𝔫.comap (algebraMap S (S ⊗[A] B)) = IsLocalRing.maximalIdeal S :=
        IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := S) 𝔫)
      have h𝔓 : 𝔓.under A = Ideal.span {f} := by
        ext σ
        rw [Ideal.mem_span_singleton]
        change Algebra.TensorProduct.includeRight (algebraMap A B σ) ∈ 𝔫 ↔ _
        rw [hincl]
        constructor
        · intro hσ
          by_contra hfσ
          exact h𝔫.ne_top (Ideal.eq_top_of_isUnit_mem _ hσ ((hunitA σ hfσ).map _))
        · rintro ⟨τ, rfl⟩
          rw [map_mul, map_mul]
          refine 𝔫.mul_mem_right _ ?_
          have : algebraMap A S f ∈ 𝔫.comap (algebraMap S (S ⊗[A] B)) := by
            rw [hcomap]; exact hfmax
          exact this
      obtain ⟨β, hβ, y, hy⟩ := exists_mem_of_liesOver hinjB hf hfS 𝔓 h𝔓 ha xC hxC
      apply hβ
      apply hJ𝔫
      rw [hJ, hy, hsmC]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    have h1 : (1 : S ⊗[A] B) ∈ J := hJtop ▸ Submodule.mem_top
    rw [hJ, one_mul, Ideal.mem_span_singleton'] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, by rw [hsmC, ← hy, mul_comm]⟩
  -- Step 2: clear denominators
  obtain ⟨y, hy⟩ := hstep1
  let φ := TensorProduct.AlgebraTensorModule.rTensor A B (Algebra.linearMap O S)
  haveI : IsLocalizedModule (Ideal.span {g}).primeCompl φ := inferInstance
  have hφι : ∀ z, φ z = ι z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul o b => rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  obtain ⟨⟨t, u⟩, htu⟩ := IsLocalizedModule.surj (Ideal.span {g}).primeCompl φ y
  have heq : φ ((u : O) • x) = φ (algebraMap A O a • t) := by
    rw [map_smul, map_smul, ← htu, hφι, algebraMap_smul]
    change (u : O) • xC = _
    rw [hy, Submonoid.smul_def, smul_comm]
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := (Ideal.span {g}).primeCompl) heq
  refine ⟨(c : O) * u, fun h => (hg.dvd_or_dvd h).elim ((hmemC _).1 c.2) ((hmemC _).1 u.2),
    (c : O) • t, ?_⟩
  rw [Submonoid.smul_def, Submonoid.smul_def] at hc
  rw [mul_smul, hc, smul_comm]

end AnalyticNormal

end StableAdams.EtaleHomotopyType
