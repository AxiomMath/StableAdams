module

public import Mathlib.FieldTheory.IsSepClosed
public import StableAdams.RingTheory.Henselian.Join.HenselianLocalRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.Henselian.Join.LocalIntegralDichotomy
import StableAdams.RingTheory.Henselian.Join.SeparablyClosedCriterion
import StableAdams.RingTheory.Henselian.Join.StrictlyHenselian
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# HS 6.3, case (1), at the join level

`isSepClosed_residueField_join_of_contrPrime`: for henselian, integrally closed `H₁, H₂ ⊇ A` with
`Hᵢ ⊆ Ā_{p̄ᵢ}`, if `p̄₁, p̄₂` are incomparable (equivalently, neither `Hᵢ → [H₁, H₂]` is local),
the residue field of the join is separably closed.  No incomparability of `p₁, p₂` in `A` is
needed: the element `μ = N₁ / (N₁ + N₂)` is built from norms `N₁ ∈ H₂`, `N₂ ∈ H₁` of witnesses
`x ∈ p̄₁ ∖ p̄₂`, `y ∈ p̄₂ ∖ p̄₁` over the fraction fields of `H₂`, `H₁`.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing IntermediateField

universe u

variable {Ω : Type u} [Field Ω]

/-- The fraction field of a subring `H ⊆ Ω`, inside `Ω`. -/
abbrev fracSubfield (H : Subring Ω) : Subfield Ω := Subfield.closure (H : Set Ω)

theorem le_fracSubfield (H : Subring Ω) : ∀ x ∈ H, x ∈ fracSubfield H := fun _ hx =>
  Subfield.subset_closure hx

theorem mem_fracSubfield_iff (H : Subring Ω) {z : Ω} :
    z ∈ fracSubfield H ↔ ∃ a ∈ H, ∃ b ∈ H, a / b = z := by
  rw [Subfield.mem_closure_iff, Subring.closure_eq]

/-- An element of the fraction field of a normal subring, integral over it, lies in it. -/
theorem mem_of_isIntegral_of_mem_fracSubfield (H : Subring Ω) [IsIntegrallyClosed H] {z : Ω}
    (hz : z ∈ fracSubfield H) (hint : IsIntegral H z) : z ∈ H := by
  let F := fracSubfield H
  letI : Algebra H F := (Subring.inclusion (fun x hx => le_fracSubfield H x hx :
    H ≤ F.toSubring)).toAlgebra
  haveI : FaithfulSMul H F := (faithfulSMul_iff_algebraMap_injective _ _).2
    (Subring.inclusion_injective _)
  haveI : IsFractionRing H F := IsFractionRing.of_field _ _ fun w => by
    obtain ⟨a, ha, b, hb, hw⟩ := (mem_fracSubfield_iff H).1 w.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by simp [← hw]; rfl)⟩
  have hint' : IsIntegral H (⟨z, hz⟩ : F) := by
    obtain ⟨p, hpm, hp⟩ := hint
    refine ⟨p, hpm, Subtype.val_injective ?_⟩
    have := Polynomial.hom_eval₂ p (algebraMap H F) (F.subtype : F →+* Ω) ⟨z, hz⟩
    rw [ZeroMemClass.coe_zero]
    change (F.subtype : F →+* Ω) _ = 0
    rw [this]; exact hp
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).1 inferInstance hint'
  have : (y : Ω) = z := congrArg Subtype.val hy
  rw [← this]; exact y.2

variable [IsAlgClosed Ω]

/-- **Norms into a normal subring**: for `x ∈ Ā` invertible in `L` (`L ⊇ H` integrally closed in
`Ω` and integral over the normal subring `H ⊇ A`), the product `N` of the conjugates of `x` over
the fraction field of `H` lies in `H`, is invertible in `L`, and `N = x x'` with `x' ∈ Ā`. -/
theorem exists_norm_mem (A H L : Subring Ω) [IsIntegrallyClosed H] (hAH : A ≤ H) (hHL : H ≤ L)
    (hLH : ∀ z ∈ L, IsIntegral H z) (hLic : ∀ z : Ω, IsIntegral L z → z ∈ L) {x : Ω}
    (hxA : IsIntegral A x) (hx0 : x ≠ 0) (hxL : x⁻¹ ∈ L) :
    ∃ x' : Ω, IsIntegral A x' ∧ x * x' ∈ H ∧ x * x' ≠ 0 ∧ (x * x')⁻¹ ∈ L := by
  classical
  set F := fracSubfield H
  have hAF : ∀ a ∈ A, a ∈ F := fun a ha => le_fracSubfield H a (hAH ha)
  let φA : A →+* F :=
    { toFun := fun a => ⟨a, hAF a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφA : (algebraMap F Ω).comp φA = algebraMap A Ω := by ext; rfl
  have hxF : IsIntegral F x := IsIntegral.map_of_comp_eq φA (RingHom.id Ω) hφA hxA
  set f := minpoly F x
  have hfm : f.Monic := minpoly.monic hxF
  set g := f.map (algebraMap F Ω)
  have hg : g.Splits := IsAlgClosed.splits _
  have hgm : g.Monic := hfm.map _
  have hmem : ∀ r, r ∈ g.roots ↔ aeval r f = 0 := fun r => by
    rw [mem_roots hgm.ne_zero, IsRoot, eval_map_algebraMap]
  have hxg : x ∈ g.roots := (hmem x).2 (minpoly.aeval F x)
  -- properties of all roots
  obtain ⟨p, hpm, hp⟩ := hxA
  obtain ⟨q, hqm, hq⟩ := hLH _ hxL
  have hroot : ∀ r ∈ g.roots, IsIntegral A r ∧ r ≠ 0 ∧ r⁻¹ ∈ L := by
    intro r hr
    have hfr := (hmem r).1 hr
    -- `r` is a root of `p`
    have hdvd : f ∣ p.map φA := minpoly.dvd F x (by
      rw [aeval_def, eval₂_map, hφA]; exact hp)
    have hr0 : r ≠ 0 := by
      rintro rfl
      have := minpoly.coeff_zero_ne_zero hxF hx0
      apply this
      have h0 : algebraMap F Ω (f.coeff 0) = 0 := by
        rw [← hfr, aeval_def, eval₂_at_zero]
      exact (algebraMap F Ω).injective (by rw [h0, map_zero])
    refine ⟨⟨p, hpm, ?_⟩, hr0, ?_⟩
    · obtain ⟨c, hc⟩ := hdvd
      have : aeval r (p.map φA) = 0 := by rw [hc, map_mul, hfr, zero_mul]
      rwa [aeval_def, eval₂_map, hφA] at this
    · -- `r⁻¹` is a root of `q`
      let φH : H →+* F :=
        { toFun := fun h => ⟨h, le_fracSubfield H h h.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hφH : (algebraMap F Ω).comp φH = algebraMap H Ω := by ext; rfl
      haveI : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx0)
      have hrevx : eval₂ (algebraMap H Ω) x q.reverse = 0 := by
        have := (eval₂_reverse_eq_zero_iff (algebraMap H Ω) x⁻¹ q).2 hq
        rwa [invOf_eq_inv, inv_inv] at this
      have hdvd' : f ∣ q.reverse.map φH := minpoly.dvd F x (by
        rw [aeval_def, eval₂_map, hφH]; exact hrevx)
      obtain ⟨c, hc⟩ := hdvd'
      have h1 : eval₂ (algebraMap H Ω) r q.reverse = 0 := by
        have : aeval r (q.reverse.map φH) = 0 := by rw [hc, map_mul, hfr, zero_mul]
        rwa [aeval_def, eval₂_map, hφH] at this
      haveI : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr0)
      have h2 : eval₂ (algebraMap H Ω) r⁻¹ q = 0 := by
        apply (eval₂_reverse_eq_zero_iff (algebraMap H Ω) r⁻¹ q).1
        rwa [invOf_eq_inv, inv_inv]
      exact hLic _ (isIntegral_mono hHL ⟨q, hqm, h2⟩)
  refine ⟨(g.roots.erase x).prod, ?_, ?_, ?_, ?_⟩
  · exact IsIntegral.multiset_prod fun r hr => (hroot r (Multiset.mem_of_mem_erase hr)).1
  all_goals rw [Multiset.prod_erase hxg]
  · -- the norm lies in `H`
    have hF : g.roots.prod ∈ F := by
      have hc := hg.coeff_zero_eq_prod_roots_of_monic hgm
      have : g.roots.prod = (-1) ^ g.natDegree * g.coeff 0 := by
        rw [hc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      rw [this, coeff_map]
      exact F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) _) (f.coeff 0).2
    refine mem_of_isIntegral_of_mem_fracSubfield H hF ?_
    exact isIntegral_mono hAH (IsIntegral.multiset_prod fun r hr => (hroot r hr).1)
  · exact Multiset.prod_ne_zero fun h0 => (hroot 0 h0).2.1 rfl
  · rw [← Multiset.map_id' g.roots, ← Multiset.prod_map_inv]
    exact Subring.multiset_prod_mem _ _ fun r hr => by
      obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hr
      exact (hroot r' hr').2.2

section Join

variable (A H₁ H₂ : Subring Ω) [HenselianLocalRing H₁] [HenselianLocalRing H₂]
  [IsIntegrallyClosed H₁] [IsIntegrallyClosed H₂] (h₁ : A ≤ H₁) (h₂ : A ≤ H₂)
  (hl₁ : H₁ ≤ locAt (intClosure A) (contrPrime H₁ h₁))
  (hl₂ : H₂ ≤ locAt (intClosure A) (contrPrime H₂ h₂))

/-- Elements of `p̄` are not invertible in the integral closure of `H`. -/
theorem mul_ne_one_of_mem_contrPrime (H : Subring Ω) [HenselianLocalRing H] (h : A ≤ H)
    {z : intClosure A} (hz : z ∈ contrPrime H h) : ∀ w ∈ intClosure H, (z : Ω) * w ≠ 1 := by
  haveI := isLocalRing_intClosure_of_henselian H
  intro w hw hzw
  have hz' : Subring.inclusion (intClosure_mono h) z ∈ maximalIdeal (intClosure H) := hz
  exact (mem_maximalIdeal _).1 hz' (isUnit_iff_exists_inv.2 ⟨⟨w, hw⟩, Subtype.ext hzw⟩)

include hl₁ hl₂ in
/-- **HS 6.3 (1) at the join level**: if `p̄₁, p̄₂` are incomparable, the residue field of the
join is separably closed. -/
theorem isSepClosed_residueField_join_of_contrPrime
    (h₁₂ : ¬ contrPrime H₁ h₁ ≤ contrPrime H₂ h₂) (h₂₁ : ¬ contrPrime H₂ h₂ ≤ contrPrime H₁ h₁) :
    letI := join_isLocalRing_of_henselian A H₁ H₂ h₁ h₂ hl₁ hl₂
    IsSepClosed (ResidueField ↥(H₁ ⊔ H₂)) := by
  letI := join_isLocalRing_of_henselian A H₁ H₂ h₁ h₂ hl₁ hl₂
  haveI := isLocalRing_intClosure_join A H₁ H₂ h₁ h₂ hl₁ hl₂
  haveI := isLocalRing_intClosure_of_henselian H₁
  haveI := isLocalRing_intClosure_of_henselian H₂
  set D := H₁ ⊔ H₂
  set L₁ := locAt (intClosure A) (contrPrime H₁ h₁)
  set L₂ := locAt (intClosure A) (contrPrime H₂ h₂)
  have hDC : D ≤ intClosure D := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : D))
  have hH₁ : H₁ ≤ intClosure H₁ := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : H₁))
  have hH₂ : H₂ ≤ intClosure H₂ := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : H₂))
  have hL₁C : ∀ z ∈ L₁, z ∈ intClosure H₁ := fun z hz => isIntegral_of_mem_locAt H₁ h₁ hz
  have hL₂C : ∀ z ∈ L₂, z ∈ intClosure H₂ := fun z hz => isIntegral_of_mem_locAt H₂ h₂ hz
  have hĀ₁ : ∀ z : intClosure A, (z : Ω) ∈ intClosure H₁ := fun z => isIntegral_mono h₁ z.2
  have hĀ₂ : ∀ z : intClosure A, (z : Ω) ∈ intClosure H₂ := fun z => isIntegral_mono h₂ z.2
  have hroot : ∀ (S : Subring Ω) (n : ℕ), 0 < n → HasRootsOfDegree n (intClosure S) :=
    fun S n hn => hasRootsOfDegree_intClosure S hn
  -- witnesses and their norms
  obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.1 h₁₂
  obtain ⟨y, hy₂, hy₁⟩ := Set.not_subset.1 h₂₁
  have hx0 : (x : Ω) ≠ 0 := primeCompl_ne_zero A (contrPrime H₂ h₂) x hx₂
  have hy0 : (y : Ω) ≠ 0 := primeCompl_ne_zero A (contrPrime H₁ h₁) y hy₁
  obtain ⟨x', hx'A, hN₁H, hN₁0, hN₁L⟩ := exists_norm_mem A H₂ L₂ h₂ hl₂
    (fun z hz => isIntegral_of_mem_locAt H₂ h₂ hz) (fun z hz => mem_locAt_of_isIntegral A _ hz)
    x.2 hx0 (inv_mem_locAt A _ hx₂)
  obtain ⟨y', hy'A, hN₂H, hN₂0, hN₂L⟩ := exists_norm_mem A H₁ L₁ h₁ hl₁
    (fun z hz => isIntegral_of_mem_locAt H₁ h₁ hz) (fun z hz => mem_locAt_of_isIntegral A _ hz)
    y.2 hy0 (inv_mem_locAt A _ hy₁)
  set N₁ : intClosure A := x * ⟨x', hx'A⟩
  set N₂ : intClosure A := y * ⟨y', hy'A⟩
  have hN₁p : N₁ ∈ contrPrime H₁ h₁ := Ideal.mul_mem_right _ _ hx₁
  have hN₂p : N₂ ∈ contrPrime H₂ h₂ := Ideal.mul_mem_right _ _ hy₂
  have hN₂n : N₂ ∉ contrPrime H₁ h₁ := not_mem_of_inv_mem A _ hN₂0 hN₂L
  have hN₁n : N₁ ∉ contrPrime H₂ h₂ := not_mem_of_inv_mem A _ hN₁0 hN₁L
  set σ : intClosure A := N₁ + N₂
  have hσ₁ : σ ∉ contrPrime H₁ h₁ := fun h => hN₂n (by
    have := (contrPrime H₁ h₁).sub_mem h hN₁p; simpa [σ] using this)
  have hσ₂ : σ ∉ contrPrime H₂ h₂ := fun h => hN₁n (by
    have := (contrPrime H₂ h₂).sub_mem h hN₂p; simpa [σ] using this)
  have hσ0 : (σ : Ω) ≠ 0 := primeCompl_ne_zero A _ σ hσ₁
  have hσi₁ : (σ : Ω)⁻¹ ∈ L₁ := inv_mem_locAt A _ hσ₁
  have hσi₂ : (σ : Ω)⁻¹ ∈ L₂ := inv_mem_locAt A _ hσ₂
  have hσD : (σ : Ω) ∈ D := D.add_mem ((le_sup_right : H₂ ≤ D) hN₁H) ((le_sup_left : H₁ ≤ D) hN₂H)
  -- `σ⁻¹ ∈ D`
  have hloc : IsLocalHom (Subring.inclusion hDC) :=
    (inclusion_isIntegral hDC fun x hx => hx).isLocalHom (Subring.inclusion_injective _)
  have hσiD : (σ : Ω)⁻¹ ∈ D := by
    have hu : IsUnit (Subring.inclusion hDC ⟨σ, hσD⟩) := isUnit_iff_exists_inv.2
      ⟨⟨(σ : Ω)⁻¹, intClosure_mono le_sup_left (hL₁C _ hσi₁)⟩, Subtype.ext (mul_inv_cancel₀ hσ0)⟩
    exact inv_mem_of_isUnit (isUnit_of_map_unit _ _ hu)
  set m : Ω := (N₁ : Ω) * (σ : Ω)⁻¹ with hmdef
  have hmD : m ∈ D := D.mul_mem ((le_sup_right : H₂ ≤ D) hN₁H) hσiD
  have hm₁ : m ∈ intClosure H₁ := (intClosure H₁).mul_mem (hĀ₁ N₁) (hL₁C _ hσi₁)
  have hm₁' : ∀ w ∈ intClosure H₁, m * w ≠ 1 := fun w hw h => by
    refine mul_ne_one_of_mem_contrPrime A H₁ h₁ hN₁p ((σ : Ω)⁻¹ * w)
      ((intClosure H₁).mul_mem (hL₁C _ hσi₁) hw) ?_
    rw [← h, hmdef]; ring
  have h1m : 1 - m = (N₂ : Ω) * (σ : Ω)⁻¹ := by
    rw [hmdef]; field_simp; simp [σ]
  have hm₂ : 1 - m ∈ intClosure H₂ := by
    rw [h1m]; exact (intClosure H₂).mul_mem (hĀ₂ N₂) (hL₂C _ hσi₂)
  have hm₂' : ∀ w ∈ intClosure H₂, (1 - m) * w ≠ 1 := fun w hw h => by
    refine mul_ne_one_of_mem_contrPrime A H₂ h₂ hN₂p ((σ : Ω)⁻¹ * w)
      ((intClosure H₂).mul_mem (hL₂C _ hσi₂) hw) ?_
    rw [← h, h1m]; ring
  refine isSepClosed_residueField_of_data A D (intClosure D) (intClosure H₁) (intClosure H₂) H₁
    H₂ hDC (intClosure_mono le_sup_left) (intClosure_mono le_sup_right) hH₁ hH₂ le_sup_left
    le_sup_right h₁ h₂ (hroot D) (hroot H₁) (hroot H₂) (fun x hx => hx) (fun x hx => hx)
    (fun x hx => hx) (fun a ha => isIntegral_mono (h₁.trans le_sup_left) ha) ?_
    (m := m) hmD hm₁ hm₁' hm₂ hm₂'
  intro c hc
  obtain ⟨a, s₁, s₂, hs₁, hs₂, rfl⟩ := intClosure_join_rep A H₁ H₂ h₁ h₂ hl₁ hl₂ hc
  have hs₁0 : (s₁ : Ω) ≠ 0 := primeCompl_ne_zero A (contrPrime H₁ h₁) s₁ hs₁
  have hs₂0 : (s₂ : Ω) ≠ 0 := primeCompl_ne_zero A (contrPrime H₂ h₂) s₂ hs₂
  refine ⟨a, s₁, s₂, a.2, s₁.2, s₂.2, hs₁0, hs₂0, ?_, ?_, by rw [div_eq_mul_inv]⟩
  · exact isIntegral_of_mem_locAt H₁ h₁ (inv_mem_locSub _ hs₁)
  · exact isIntegral_of_mem_locAt H₂ h₂ (inv_mem_locSub _ hs₂)

end Join

end StableAdams.HenselianJoin
