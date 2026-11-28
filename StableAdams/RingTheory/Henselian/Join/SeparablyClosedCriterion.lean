module

public import StableAdams.RingTheory.Henselian.Join.HenselianLocalRing
public import StableAdams.RingTheory.Henselian.Join.Approximation
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.Henselian.NormalDomainCriterion
import StableAdams.RingTheory.Henselian.KummerArtinSchreier
import StableAdams.FieldTheory.IsAlgClosed.SepClosedCriterion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict-henselian clause: the residue-field core

Fix an algebraically closed field `κ`, a subring `A₀ ⊆ κ`, `B = intClosure A₀` and two primes
`P₁, P₂` of `B` with localizations `Lᵢ = B_{Pᵢ} ⊆ κ`.  Let `k ⊆ κ` be a subfield containing `A₀`
and subrings `Rᵢ ⊆ k ∩ Lᵢ` with `Lᵢ` integral over `Rᵢ`.  Assume `κ = B_U` (every element is
`b / (σ₁ σ₂)` with `σᵢ ∉ Pᵢ`) and that some `μ ∈ k` lies in `𝔪(L₁)` with `1 - μ ∈ 𝔪(L₂)`.
Then `k` is separably closed (`isSepClosed_of_core`).

This is the residue-field form of Artin's strictness theorem (HS 6.1, second clause), proved by a
Schmidt-type argument: for each subfield `F ⊇ k`, the subrings `Lᵢ ∩ F` are henselian (they are
normal with local integral closure `Lᵢ`), they satisfy the additive approximation property and
generate `F` (via norms of denominators, `exists_norm`), hence `F` is Kummer and
Artin–Schreier closed (`kummer_restr`, `artinSchreier_restr`), and `isSepClosed_of_closedAt`
applies.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing

universe u

variable {κ : Type u} [Field κ] [IsAlgClosed κ] (A₀ : Subring κ)

section Loc

variable (P : Ideal (intClosure A₀)) [P.IsPrime]

theorem primeCompl_ne_zero : ∀ s ∈ P.primeCompl, ((s : intClosure A₀) : κ) ≠ 0 := by
  intro s hs h
  exact hs (by rw [show s = 0 from Subtype.ext h]; exact P.zero_mem)

instance locAt_isLocalRing : IsLocalRing (locAt (intClosure A₀) P) := by
  haveI := isLocalization_locSub (intClosure A₀) P.primeCompl (primeCompl_ne_zero A₀ P)
  exact IsLocalization.AtPrime.isLocalRing (locAt (intClosure A₀) P) P

theorem inv_mem_locAt {σ : intClosure A₀} (hσ : σ ∉ P) : (σ : κ)⁻¹ ∈ locAt (intClosure A₀) P :=
  inv_mem_locSub _ hσ

/-- An element of `B` invertible in `B_P` is not in `P`. -/
theorem not_mem_of_inv_mem {σ : intClosure A₀} (h0 : (σ : κ) ≠ 0)
    (h : (σ : κ)⁻¹ ∈ locAt (intClosure A₀) P) : σ ∉ P := by
  obtain ⟨a, s, hs, ha⟩ := h
  intro hσ
  apply hs
  have : s = σ * a := by
    apply Subtype.ext
    change (s : κ) = σ * a
    rw [← ha]; field_simp
  rw [this]; exact P.mul_mem_right _ hσ

/-- `B_P` is integrally closed in `κ`. -/
theorem mem_locAt_of_isIntegral {x : κ} (hx : IsIntegral (locAt (intClosure A₀) P) x) :
    x ∈ locAt (intClosure A₀) P :=
  mem_locSub_of_isIntegral A₀ P.primeCompl (primeCompl_ne_zero A₀ P) hx

end Loc

section Abstract

variable {A₀}

/-- Ring automorphisms fixing a subring `S` preserve integrality over `S`. -/
theorem isIntegral_map_of_fix (S : Subring κ) (τ : κ ≃+* κ) (hτ : ∀ r ∈ S, τ r = r) {x : κ}
    (hx : IsIntegral S x) : IsIntegral S (τ x) := by
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p, hpm, ?_⟩
  have : (τ : κ →+* κ).comp (algebraMap S κ) = algebraMap S κ := by
    ext r; exact hτ r r.2
  have h2 := Polynomial.hom_eval₂ p (algebraMap S κ) (τ : κ →+* κ) x
  rw [hp, map_zero] at h2
  change eval₂ (algebraMap S κ) (τ x) p = 0
  rw [← this]; exact h2.symm

variable (L : Subring κ) (R : Subring κ)
  (hLic : ∀ x : κ, IsIntegral L x → x ∈ L) (hRL : ∀ x ∈ L, IsIntegral R x) (hRle : R ≤ L)

include hLic hRL hRle in
theorem map_mem_of_fix (τ : κ ≃+* κ) (hτ : ∀ r ∈ R, τ r = r) {x : κ} (hx : x ∈ L) : τ x ∈ L :=
  hLic _ (isIntegral_mono hRle (isIntegral_map_of_fix R τ hτ (hRL x hx)))

include hLic hRL hRle in
/-- Automorphisms fixing `R` preserve the units of `L`. -/
theorem map_inv_mem_of_fix (τ : κ ≃+* κ) (hτ : ∀ r ∈ R, τ r = r) {x : κ} (hx : x⁻¹ ∈ L) :
    (τ x)⁻¹ ∈ L := by
  rw [← map_inv₀]; exact map_mem_of_fix L R hLic hRL hRle τ hτ hx

variable (F : Subfield κ) (hRF : ∀ r ∈ R, r ∈ F) (hAF : ∀ a ∈ A₀, a ∈ F)
  (halg : ∀ x : κ, IsIntegral F x)

include hLic hRL hRle hRF hAF halg in
/-- **Norms of denominators**: for `σ ∈ B` invertible in `L`, the product `N` of the conjugates
of `σ` over `F` lies in `F ∩ B`, is invertible in `L`, and `N = σ σ'` with `σ' ∈ B`. -/
theorem exists_norm (hBL : ∀ b ∈ intClosure A₀, b ∈ L) {σ : κ} (hσB : σ ∈ intClosure A₀)
    (hσ0 : σ ≠ 0) (hσL : σ⁻¹ ∈ L) :
    ∃ σ' ∈ intClosure A₀, σ * σ' ∈ F ∧ σ * σ' ≠ 0 ∧ (σ * σ')⁻¹ ∈ L := by
  classical
  haveI : Normal F κ := normal_iff.2 fun x => ⟨halg x, IsAlgClosed.splits _⟩
  set f := minpoly F σ with hfdef
  have hfm : f.Monic := minpoly.monic (halg σ)
  set g := f.map (algebraMap F κ) with hgdef
  have hg : g.Splits := IsAlgClosed.splits _
  have hgm : g.Monic := hfm.map _
  have hσg : σ ∈ g.roots := by
    rw [mem_roots hgm.ne_zero, IsRoot, hgdef, eval_map_algebraMap]; exact minpoly.aeval F σ
  -- every root is a conjugate of `σ`
  have hconj : ∀ r ∈ g.roots, ∃ τ : κ ≃ₐ[F] κ, τ σ = r := by
    intro r hr
    rw [mem_roots hgm.ne_zero, IsRoot, hgdef, eval_map_algebraMap] at hr
    have he : minpoly F r = minpoly F σ :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (halg σ)) hr hfm).symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := κ)).1 he
    exact ⟨τ, hτ⟩
  have hfixR : ∀ τ : κ ≃ₐ[F] κ, ∀ r ∈ R, (τ : κ ≃+* κ) r = r := fun τ r hr => by
    have := τ.commutes (⟨r, hRF r hr⟩ : F); exact this
  have hfixA : ∀ τ : κ ≃ₐ[F] κ, ∀ a ∈ A₀, (τ : κ ≃+* κ) a = a := fun τ a ha => by
    have := τ.commutes (⟨a, hAF a ha⟩ : F); exact this
  have hroot : ∀ r ∈ g.roots, r ∈ intClosure A₀ ∧ r ≠ 0 ∧ r⁻¹ ∈ L := by
    intro r hr
    obtain ⟨τ, rfl⟩ := hconj r hr
    refine ⟨isIntegral_map_of_fix A₀ (τ : κ ≃+* κ) (hfixA τ) hσB, ?_, ?_⟩
    · exact (_root_.map_ne_zero _).2 hσ0
    · exact map_inv_mem_of_fix L R hLic hRL hRle (τ : κ ≃+* κ) (hfixR τ) hσL
  refine ⟨(g.roots.erase σ).prod, Subring.multiset_prod_mem _ _ fun r hr =>
    (hroot r (Multiset.mem_of_mem_erase hr)).1, ?_⟩
  rw [Multiset.prod_erase hσg]
  refine ⟨?_, ?_, ?_⟩
  · have hc := hg.coeff_zero_eq_prod_roots_of_monic hgm
    have : g.roots.prod = (-1) ^ g.natDegree * g.coeff 0 := by
      rw [hc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [this, hgdef, coeff_map]
    exact F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) _) (f.coeff 0).2
  · exact Multiset.prod_ne_zero fun h0 => (hroot 0 h0).2.1 rfl
  · rw [← Multiset.map_id' g.roots, ← Multiset.prod_map_inv]
    exact Subring.multiset_prod_mem _ _ fun r hr => by
      obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hr
      exact (hroot r' hr').2.2

end Abstract

section Restrict

/-- `L ∩ F` as a subring of `F`. -/
def restr (L : Subring κ) (F : Subfield κ) : Subring F := L.comap (F.subtype : F →+* κ)

variable (L : Subring κ) [IsLocalRing L] (F : Subfield κ)

theorem mem_restr {x : F} : x ∈ restr L F ↔ (x : κ) ∈ L := Iff.rfl

theorem isUnit_restr_iff (x : restr L F) :
    IsUnit x ↔ IsUnit (⟨(x : κ), x.2⟩ : L) := by
  constructor
  · intro hu
    exact hu.map (show restr L F →+* L from
      { toFun := fun y => ⟨(y : κ), y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl })
  · intro hu
    have hi : ((x : F) : κ)⁻¹ ∈ L := inv_mem_of_isUnit hu
    have h0 : (x : F) ≠ 0 := fun h => by
      have := hu.ne_zero; exact this (Subtype.ext (by simp [h]))
    refine isUnit_iff_exists_inv.2 ⟨⟨(x : F)⁻¹, by
      change (((x : F)⁻¹ : F) : κ) ∈ L; rw [Subfield.coe_inv]; exact hi⟩, ?_⟩
    apply Subtype.ext; exact mul_inv_cancel₀ h0

instance restr_isLocalRing : IsLocalRing (restr L F) := by
  haveI : Nontrivial (restr L F) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, isUnit_restr_iff] at ha hb ⊢
  have := IsLocalRing.nonunits_add ha hb
  exact this

theorem isMax_restr_iff {x : F} : IsMax (restr L F) x ↔ IsMax L (x : κ) := by
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hm ?_⟩
    exact (isUnit_restr_iff L F ⟨x, hx⟩).2 hu
  · rintro ⟨hx, hm⟩
    refine ⟨hx, (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hm ?_⟩
    exact (isUnit_restr_iff L F ⟨x, hx⟩).1 hu

end Restrict

section Hensel

variable (L : Subring κ) [IsLocalRing L] (hLic : ∀ x : κ, IsIntegral L x → x ∈ L)
  (R : Subring κ) (hRL : ∀ x ∈ L, IsIntegral R x) (hRle : R ≤ L)
  (F : Subfield κ) (hRF : ∀ r ∈ R, r ∈ F)

/-- The algebra structure `L ∩ F → κ`. -/
@[reducible] noncomputable def restrAlg : Algebra (restr L F) κ :=
  ((F.subtype : F →+* κ).comp (restr L F).subtype).toAlgebra

include hLic hRL hRle hRF in
/-- **`L ∩ F` is henselian** when `F` is its fraction field: it is normal and its integral
closure in `κ` is the local ring `L`. -/
theorem restr_henselian (hGEN : ∀ z : F, ∃ x y : F, (x : κ) ∈ L ∧ (y : κ) ∈ L ∧ z = x / y) :
    HenselianLocalRing (restr L F) := by
  letI := restrAlg L F
  have hinj : Function.Injective (algebraMap (restr L F) κ) := fun a b h =>
    Subtype.val_injective (Subtype.val_injective h)
  haveI : FaithfulSMul (restr L F) κ := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  -- integrality over `restr L F` vs over `L`
  let ι : restr L F →+* L :=
    { toFun := fun y => ⟨(y : κ), y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hiL : ∀ x : κ, IsIntegral (restr L F) x → IsIntegral L x := fun x hx =>
    IsIntegral.map_of_comp_eq ι (RingHom.id κ) (by ext; rfl) hx
  let ρ : R →+* restr L F :=
    { toFun := fun r => ⟨⟨r, hRF r r.2⟩, hRle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hiR : ∀ x : κ, IsIntegral R x → IsIntegral (restr L F) x := fun x hx =>
    IsIntegral.map_of_comp_eq ρ (RingHom.id κ) (by ext; rfl) hx
  -- fraction field and normality
  haveI : IsFractionRing (restr L F) F := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, y, hx, hy, rfl⟩ := hGEN z
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
  haveI : IsIntegrallyClosed (restr L F) := by
    rw [isIntegrallyClosed_iff F]
    intro x hx
    have hxκ : IsIntegral (restr L F) (x : κ) := by
      have := IsIntegral.map_of_comp_eq (RingHom.id (restr L F)) (F.subtype : F →+* κ)
        (by ext; rfl) hx
      exact this
    exact ⟨⟨x, hLic _ (hiL _ hxκ)⟩, rfl⟩
  -- the integral closure is `L`
  have hmem : ∀ x : κ, x ∈ integralClosure (restr L F) κ ↔ x ∈ L := fun x =>
    ⟨fun h => hLic _ (hiL _ h), fun h => hiR _ (hRL x h)⟩
  let e : L →+* integralClosure (restr L F) κ :=
    { toFun := fun y => ⟨(y : κ), (hmem _).2 y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have he : Function.Surjective e := fun y => ⟨⟨(y : κ), (hmem _).1 y.2⟩, rfl⟩
  haveI : Nontrivial (integralClosure (restr L F) κ) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hE : IsLocalRing (integralClosure (restr L F) κ) := IsLocalRing.of_surjective' e he
  exact henselianLocalRing_of_isLocalRing_integralClosure hE

end Hensel

section FieldClosed

/-- In a local subring, a unit plus an element of the maximal ideal is a unit. -/
theorem unit_add_isMax {L : Subring κ} [IsLocalRing L] {u m : κ} (hu : u ∈ L) (hu0 : u ≠ 0)
    (hui : u⁻¹ ∈ L) (hm : IsMax L m) : u + m ≠ 0 ∧ (u + m)⁻¹ ∈ L := by
  have hm' : IsMax L (u⁻¹ * m) := hm.mul_left hui
  have h1 := hm'.one_add_ne_zero
  have h2 := inv_mem_of_isUnit hm'.isUnit_one_add
  have e : u + m = u * (1 + u⁻¹ * m) := by field_simp
  refine ⟨by rw [e]; exact mul_ne_zero hu0 h1, ?_⟩
  rw [e, mul_inv]; exact L.mul_mem hui h2

variable (L₁ L₂ : Subring κ) [IsLocalRing L₁] [IsLocalRing L₂] (F : Subfield κ)
  (hBL₁ : ∀ b ∈ intClosure A₀, b ∈ L₁) (hBL₂ : ∀ b ∈ intClosure A₀, b ∈ L₂)
  (hRep : ∀ y ∈ F, ∃ t N₁ N₂ : κ, t ∈ F ∧ N₁ ∈ F ∧ N₂ ∈ F ∧ t ∈ intClosure A₀ ∧
    N₁ ∈ intClosure A₀ ∧ N₂ ∈ intClosure A₀ ∧ N₁ ≠ 0 ∧ N₂ ≠ 0 ∧ N₁⁻¹ ∈ L₁ ∧ N₂⁻¹ ∈ L₂ ∧
    y = t / (N₁ * N₂))
  {μ : κ} (hμF : μ ∈ F) (hμ₁ : IsMax L₁ μ) (hμ₂ : IsMax L₂ (1 - μ))

include hBL₁ hBL₂ hRep in
/-- (GEN) `F` is the fraction field of `L₁ ∩ L₂ ∩ F`. -/
theorem gen_restr (z : F) : ∃ t s : F, t ∈ restr L₁ F ∧ t ∈ restr L₂ F ∧ s ∈ restr L₁ F ∧
    s ∈ restr L₂ F ∧ z = t / s := by
  obtain ⟨t, N₁, N₂, htF, h₁F, h₂F, htB, h₁B, h₂B, -, -, -, -, he⟩ := hRep z z.2
  refine ⟨⟨t, htF⟩, ⟨N₁ * N₂, F.mul_mem h₁F h₂F⟩, hBL₁ t htB, hBL₂ t htB,
    L₁.mul_mem (hBL₁ _ h₁B) (hBL₁ _ h₂B), L₂.mul_mem (hBL₂ _ h₁B) (hBL₂ _ h₂B), ?_⟩
  apply Subtype.ext
  simp only [Subfield.coe_div, Subfield.coe_mul]
  exact he

include hBL₁ hBL₂ hRep hμF hμ₁ hμ₂ in
/-- (AA) **Additive approximation**: every `y ∈ F` is `m₁ + m₂` with `mᵢ ∈ 𝔪(Lᵢ) ∩ F`. -/
theorem aa_restr (y : F) : ∃ a b : F, IsMax (restr L₁ F) a ∧ IsMax (restr L₂ F) b ∧ y = a + b := by
  obtain ⟨t, N₁, N₂, htF, h₁F, h₂F, htB, h₁B, h₂B, h₁0, h₂0, h₁L, h₂L, he⟩ := hRep y y.2
  -- units
  have hν₁ : IsMax L₁ (-μ) := hμ₁.neg
  have h1μ₁ := unit_add_isMax L₁.one_mem one_ne_zero (by rw [inv_one]; exact L₁.one_mem) hν₁
  rw [← sub_eq_add_neg] at h1μ₁
  have hν₂ : IsMax L₂ (-(1 - μ)) := hμ₂.neg
  have hμu₂ := unit_add_isMax L₂.one_mem one_ne_zero (by rw [inv_one]; exact L₂.one_mem) hν₂
  rw [show (1 : κ) + -(1 - μ) = μ by ring] at hμu₂
  set δ := N₂ * μ + N₁ * (1 - μ) with hδ
  -- `δ` is a unit in `L₁`
  have hδ₁ : δ ≠ 0 ∧ δ⁻¹ ∈ L₁ := by
    have hu : N₁ * (1 - μ) ∈ L₁ := L₁.mul_mem (hBL₁ _ h₁B) (L₁.sub_mem L₁.one_mem hμ₁.1)
    have hu0 : N₁ * (1 - μ) ≠ 0 := mul_ne_zero h₁0 h1μ₁.1
    have hui : (N₁ * (1 - μ))⁻¹ ∈ L₁ := by rw [mul_inv]; exact L₁.mul_mem h₁L h1μ₁.2
    have := unit_add_isMax hu hu0 hui (hμ₁.mul_left (hBL₁ _ h₂B))
    rwa [add_comm] at this
  have hμL₂ : μ ∈ L₂ := by
    have := L₂.sub_mem L₂.one_mem hμ₂.1; rwa [sub_sub_cancel] at this
  have hδ₂ : δ ≠ 0 ∧ δ⁻¹ ∈ L₂ := by
    have hu : N₂ * μ ∈ L₂ := L₂.mul_mem (hBL₂ _ h₂B) hμL₂
    have hu0 : N₂ * μ ≠ 0 := mul_ne_zero h₂0 hμu₂.1
    have hui : (N₂ * μ)⁻¹ ∈ L₂ := by rw [mul_inv]; exact L₂.mul_mem h₂L hμu₂.2
    exact unit_add_isMax hu hu0 hui (hμ₂.mul_left (hBL₂ _ h₁B))
  have hm₁ : IsMax L₁ (μ * (t * N₁⁻¹ * δ⁻¹)) :=
    hμ₁.mul_right (L₁.mul_mem (L₁.mul_mem (hBL₁ _ htB) h₁L) hδ₁.2)
  have hm₂ : IsMax L₂ ((1 - μ) * (t * N₂⁻¹ * δ⁻¹)) :=
    hμ₂.mul_right (L₂.mul_mem (L₂.mul_mem (hBL₂ _ htB) h₂L) hδ₂.2)
  have hδF : δ ∈ F := F.add_mem (F.mul_mem h₂F hμF) (F.mul_mem h₁F (F.sub_mem F.one_mem hμF))
  have hm₁F : μ * (t * N₁⁻¹ * δ⁻¹) ∈ F :=
    F.mul_mem hμF (F.mul_mem (F.mul_mem htF (F.inv_mem h₁F)) (F.inv_mem hδF))
  have hm₂F : (1 - μ) * (t * N₂⁻¹ * δ⁻¹) ∈ F :=
    F.mul_mem (F.sub_mem F.one_mem hμF) (F.mul_mem (F.mul_mem htF (F.inv_mem h₂F)) (F.inv_mem hδF))
  refine ⟨⟨_, hm₁F⟩, ⟨_, hm₂F⟩, (isMax_restr_iff L₁ F).2 hm₁, (isMax_restr_iff L₂ F).2 hm₂, ?_⟩
  apply Subtype.ext
  simp only [Subfield.coe_add]
  rw [he]
  have hδ0 := hδ₁.1
  field_simp
  rfl

variable (hLic₁ : ∀ x : κ, IsIntegral L₁ x → x ∈ L₁) (hLic₂ : ∀ x : κ, IsIntegral L₂ x → x ∈ L₂)
  (R₁ R₂ : Subring κ) (hRL₁ : ∀ x ∈ L₁, IsIntegral R₁ x) (hRL₂ : ∀ x ∈ L₂, IsIntegral R₂ x)
  (hRle₁ : R₁ ≤ L₁) (hRle₂ : R₂ ≤ L₂) (hRF₁ : ∀ r ∈ R₁, r ∈ F) (hRF₂ : ∀ r ∈ R₂, r ∈ F)

include hBL₁ hBL₂ hRep hμF hμ₁ hμ₂ hLic₁ hLic₂ hRL₁ hRL₂ hRle₁ hRle₂ hRF₁ hRF₂ in
/-- **`F` is Kummer closed.** -/
theorem kummer_restr {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : κ} (hζF : ζ ∈ F) (hζ : IsPrimitiveRoot ζ ℓ)
    {a : κ} (haF : a ∈ F) (ha0 : a ≠ 0) : ∃ x ∈ F, x ^ ℓ = a := by
  have hgen₁ : ∀ z : F, ∃ x y : F, (x : κ) ∈ L₁ ∧ (y : κ) ∈ L₁ ∧ z = x / y := fun z => by
    obtain ⟨t, s, h1, -, h3, -, h⟩ := gen_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep z
    exact ⟨t, s, h1, h3, h⟩
  have hgen₂ : ∀ z : F, ∃ x y : F, (x : κ) ∈ L₂ ∧ (y : κ) ∈ L₂ ∧ z = x / y := fun z => by
    obtain ⟨t, s, -, h2, -, h4, h⟩ := gen_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep z
    exact ⟨t, s, h2, h4, h⟩
  haveI := restr_henselian L₁ hLic₁ R₁ hRL₁ hRle₁ F hRF₁ hgen₁
  haveI := restr_henselian L₂ hLic₂ R₂ hRL₂ hRle₂ F hRF₂ hgen₂
  have hζB : ζ ∈ intClosure A₀ :=
    ⟨X ^ ℓ - 1, monic_X_pow_sub_C 1 hℓ.ne_zero, by simp [hζ.pow_eq_one]⟩
  set ζF : F := ⟨ζ, hζF⟩
  -- the Hensel input on each side
  have hK : ∀ (L : Subring κ) [IsLocalRing L] [HenselianLocalRing (restr L F)],
      (∀ b ∈ intClosure A₀, b ∈ L) → ∀ b : F, IsMax (restr L F) b →
        ∃ x : F, x ^ ℓ = 1 + (ζF - 1) ^ ℓ * b := by
    intro L _ _ hBL b hb
    set ζR : restr L F := ⟨ζF, hBL ζ hζB⟩
    have hζR : IsPrimitiveRoot ζR ℓ :=
      IsPrimitiveRoot.of_map_of_injective (f := (F.subtype : F →+* κ).comp (restr L F).subtype)
        hζ (fun x y h => Subtype.val_injective (Subtype.val_injective h))
    obtain ⟨x, hx⟩ := HenselianLocalRing.exists_pow_eq_one_add hℓ hζR (m := (⟨b, hb.1⟩ : restr L F)) hb.2
    refine ⟨x, ?_⟩
    have := congrArg Subtype.val hx
    simpa using this
  have hc₁ : (ζF - 1) ^ ℓ ∈ restr L₁ F := (restr L₁ F).pow_mem
    ((restr L₁ F).sub_mem (hBL₁ ζ hζB) (restr L₁ F).one_mem) ℓ
  have hc₂ : (ζF - 1) ^ ℓ ∈ restr L₂ F := (restr L₂ F).pow_mem
    ((restr L₂ F).sub_mem (hBL₂ ζ hζB) (restr L₂ F).one_mem) ℓ
  have hc0 : (ζF - 1) ^ ℓ ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun h =>
    hζ.ne_one hℓ.one_lt (congrArg Subtype.val h))
  have hgood := good_of_ne_zero (aa_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep hμF hμ₁ hμ₂)
    (gen_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep) hc₁ hc₂ hc₁ hc₂ hc0 hc0
    (z := (⟨a, haF⟩ : F)) (fun h => ha0 (congrArg Subtype.val h))
  obtain ⟨x, hx⟩ := exists_pow_eq_of_good (hK L₁ hBL₁) (hK L₂ hBL₂) hgood
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

include hBL₁ hBL₂ hRep hμF hμ₁ hμ₂ hLic₁ hLic₂ hRL₁ hRL₂ hRle₁ hRle₂ hRF₁ hRF₂ in
/-- **`F` is Artin–Schreier closed** in characteristic `p`. -/
theorem artinSchreier_restr (p : ℕ) [Fact p.Prime] [CharP κ p] {a : κ} (haF : a ∈ F) :
    ∃ x ∈ F, x ^ p - x = a := by
  have hgen₁ : ∀ z : F, ∃ x y : F, (x : κ) ∈ L₁ ∧ (y : κ) ∈ L₁ ∧ z = x / y := fun z => by
    obtain ⟨t, s, h1, -, h3, -, h⟩ := gen_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep z
    exact ⟨t, s, h1, h3, h⟩
  have hgen₂ : ∀ z : F, ∃ x y : F, (x : κ) ∈ L₂ ∧ (y : κ) ∈ L₂ ∧ z = x / y := fun z => by
    obtain ⟨t, s, -, h2, -, h4, h⟩ := gen_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep z
    exact ⟨t, s, h2, h4, h⟩
  haveI := restr_henselian L₁ hLic₁ R₁ hRL₁ hRle₁ F hRF₁ hgen₁
  haveI := restr_henselian L₂ hLic₂ R₂ hRL₂ hRle₂ F hRF₂ hgen₂
  have hA : ∀ (L : Subring κ) [IsLocalRing L] [HenselianLocalRing (restr L F)],
      ∀ b : F, IsMax (restr L F) b → ∃ x : F, x ^ p - x = b := by
    intro L _ _ b hb
    obtain ⟨x, hx⟩ := HenselianLocalRing.exists_pow_sub_eq p (m := (⟨b, hb.1⟩ : restr L F)) hb.2
    exact ⟨x, by simpa using congrArg Subtype.val hx⟩
  obtain ⟨x, hx⟩ := exists_pow_sub_eq_of_approx p (aa_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep hμF hμ₁ hμ₂)
    (hA L₁) (hA L₂) ⟨a, haF⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

end FieldClosed

section Main

variable {A₀} (L₁ L₂ : Subring κ) [IsLocalRing L₁] [IsLocalRing L₂]
  (hLic₁ : ∀ x : κ, IsIntegral L₁ x → x ∈ L₁) (hLic₂ : ∀ x : κ, IsIntegral L₂ x → x ∈ L₂)
  (hBL₁ : ∀ b ∈ intClosure A₀, b ∈ L₁) (hBL₂ : ∀ b ∈ intClosure A₀, b ∈ L₂)
  (R₁ R₂ : Subring κ) (hRL₁ : ∀ x ∈ L₁, IsIntegral R₁ x) (hRL₂ : ∀ x ∈ L₂, IsIntegral R₂ x)
  (hRle₁ : R₁ ≤ L₁) (hRle₂ : R₂ ≤ L₂)
  (hC1 : ∀ x : κ, ∃ b σ₁ σ₂ : κ, b ∈ intClosure A₀ ∧ σ₁ ∈ intClosure A₀ ∧ σ₂ ∈ intClosure A₀ ∧
    σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁⁻¹ ∈ L₁ ∧ σ₂⁻¹ ∈ L₂ ∧ x = b / (σ₁ * σ₂))

include hC1 in
/-- Every element of `κ` is integral over any subfield containing `A₀`. -/
theorem isIntegral_of_C1 (F : Subfield κ) (hAF : ∀ a ∈ A₀, a ∈ F) (x : κ) : IsIntegral F x := by
  obtain ⟨b, σ₁, σ₂, hb, h₁, h₂, -, -, -, -, rfl⟩ := hC1 x
  let φ : A₀ →+* F :=
    { toFun := fun a => ⟨a, hAF a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : ∀ y ∈ intClosure A₀, IsIntegral F y := fun y hy =>
    IsIntegral.map_of_comp_eq φ (RingHom.id κ) (by ext; rfl) hy
  rw [div_eq_mul_inv]
  exact (hi b hb).mul ((hi σ₁ h₁).mul (hi σ₂ h₂)).inv

include hLic₁ hLic₂ hBL₁ hBL₂ hRL₁ hRL₂ hRle₁ hRle₂ hC1 in
/-- (Rep) Every `y ∈ F` is `t / (N₁ N₂)` with `t, Nᵢ ∈ B ∩ F`, `Nᵢ` invertible in `Lᵢ`. -/
theorem rep_of_C1 (F : Subfield κ) (hAF : ∀ a ∈ A₀, a ∈ F) (hRF₁ : ∀ r ∈ R₁, r ∈ F)
    (hRF₂ : ∀ r ∈ R₂, r ∈ F) :
    ∀ y ∈ F, ∃ t N₁ N₂ : κ, t ∈ F ∧ N₁ ∈ F ∧ N₂ ∈ F ∧ t ∈ intClosure A₀ ∧
      N₁ ∈ intClosure A₀ ∧ N₂ ∈ intClosure A₀ ∧ N₁ ≠ 0 ∧ N₂ ≠ 0 ∧ N₁⁻¹ ∈ L₁ ∧ N₂⁻¹ ∈ L₂ ∧
      y = t / (N₁ * N₂) := by
  intro y hy
  have halg := isIntegral_of_C1 L₁ L₂ hC1 F hAF
  obtain ⟨b, σ₁, σ₂, hb, h₁, h₂, h₁0, h₂0, h₁L, h₂L, rfl⟩ := hC1 y
  obtain ⟨σ₁', h₁'B, hN₁F, hN₁0, hN₁L⟩ :=
    exists_norm L₁ R₁ hLic₁ hRL₁ hRle₁ F hRF₁ hAF halg hBL₁ h₁ h₁0 h₁L
  obtain ⟨σ₂', h₂'B, hN₂F, hN₂0, hN₂L⟩ :=
    exists_norm L₂ R₂ hLic₂ hRL₂ hRle₂ F hRF₂ hAF halg hBL₂ h₂ h₂0 h₂L
  have h₁'0 : σ₁' ≠ 0 := right_ne_zero_of_mul hN₁0
  have h₂'0 : σ₂' ≠ 0 := right_ne_zero_of_mul hN₂0
  have he : b / (σ₁ * σ₂) = (b * σ₁' * σ₂') / ((σ₁ * σ₁') * (σ₂ * σ₂')) := by
    field_simp
  refine ⟨b * σ₁' * σ₂', σ₁ * σ₁', σ₂ * σ₂', ?_, hN₁F, hN₂F, ?_, ?_, ?_, hN₁0, hN₂0, hN₁L,
    hN₂L, he⟩
  · have : b * σ₁' * σ₂' = b / (σ₁ * σ₂) * ((σ₁ * σ₁') * (σ₂ * σ₂')) := by
      rw [he]; field_simp
    rw [this]; exact F.mul_mem hy (F.mul_mem hN₁F hN₂F)
  · exact (intClosure A₀).mul_mem ((intClosure A₀).mul_mem hb h₁'B) h₂'B
  · exact (intClosure A₀).mul_mem h₁ h₁'B
  · exact (intClosure A₀).mul_mem h₂ h₂'B

include hLic₁ hLic₂ hBL₁ hBL₂ hRL₁ hRL₂ hRle₁ hRle₂ hC1 in
/-- **The residue-field form of Artin's strictness theorem.** -/
theorem isSepClosed_of_core (k : Subfield κ) (hAk : ∀ a ∈ A₀, a ∈ k) (hRk₁ : ∀ r ∈ R₁, r ∈ k)
    (hRk₂ : ∀ r ∈ R₂, r ∈ k) {μ : κ} (hμk : μ ∈ k) (hμ₁ : IsMax L₁ μ)
    (hμ₂ : IsMax L₂ (1 - μ)) : IsSepClosed k := by
  -- the subfield of `κ` generated by an embedded finite extension
  have key : ∀ (E : Type u) [Field E] [Algebra k E] (ι : E →ₐ[k] κ),
      let F : Subfield κ := ι.fieldRange.toSubfield
      (∀ a ∈ A₀, a ∈ F) ∧ (∀ r ∈ R₁, r ∈ F) ∧ (∀ r ∈ R₂, r ∈ F) ∧ μ ∈ F := by
    intro E _ _ ι
    have hk : ∀ x ∈ k, x ∈ ι.fieldRange.toSubfield := fun x hx =>
      ι.fieldRange.algebraMap_mem (⟨x, hx⟩ : k)
    exact ⟨fun a ha => hk a (hAk a ha), fun r hr => hk r (hRk₁ r hr),
      fun r hr => hk r (hRk₂ r hr), hk μ hμk⟩
  refine isSepClosed_of_closedAt k κ ?_ ?_
  · intro E _ _ _ ι ℓ hℓ ζ hζ a ha
    obtain ⟨hAF, hRF₁, hRF₂, hμF⟩ := key E ι
    set F : Subfield κ := ι.fieldRange.toSubfield
    have hRep := rep_of_C1 L₁ L₂ hLic₁ hLic₂ hBL₁ hBL₂ R₁ R₂ hRL₁ hRL₂ hRle₁ hRle₂ hC1 F hAF
      hRF₁ hRF₂
    have hζ' : IsPrimitiveRoot (ι ζ) ℓ := hζ.map_of_injective ι.injective
    obtain ⟨x, hxF, hx⟩ := kummer_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep hμF hμ₁ hμ₂ hLic₁ hLic₂ R₁ R₂
      hRL₁ hRL₂ hRle₁ hRle₂ hRF₁ hRF₂ hℓ (ζ := ι ζ) ⟨ζ, rfl⟩ hζ' (a := ι a) ⟨a, rfl⟩
      ((_root_.map_ne_zero ι).2 ha)
    obtain ⟨e, rfl⟩ := hxF
    exact ⟨e, ι.injective (by rw [map_pow]; exact hx)⟩
  · intro E _ _ _ ι p hp hch a
    obtain ⟨hAF, hRF₁, hRF₂, hμF⟩ := key E ι
    set F : Subfield κ := ι.fieldRange.toSubfield
    have hRep := rep_of_C1 L₁ L₂ hLic₁ hLic₂ hBL₁ hBL₂ R₁ R₂ hRL₁ hRL₂ hRle₁ hRle₂ hC1 F hAF
      hRF₁ hRF₂
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
    obtain ⟨x, hxF, hx⟩ := artinSchreier_restr A₀ L₁ L₂ F hBL₁ hBL₂ hRep hμF hμ₁ hμ₂ hLic₁ hLic₂
      R₁ R₂ hRL₁ hRL₂ hRle₁ hRle₂ hRF₁ hRF₂ p (a := ι a) ⟨a, rfl⟩
    obtain ⟨e, rfl⟩ := hxF
    exact ⟨e, ι.injective (by rw [map_sub, map_pow]; exact hx)⟩

end Main

end StableAdams.HenselianJoin
