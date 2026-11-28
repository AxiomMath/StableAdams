module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.RingTheory.Henselian.Join.LocalRing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A henselian criterion for normal local domains

`henselianLocalRing_of_isLocalRing_integralClosure`: let `D` be an integrally closed local domain
and `Ω` an algebraically closed field containing `D`.  If the integral closure of `D` in `Ω` is a
local ring, then `D` is henselian.

Proof.  A monic `f` with a simple residue root `ā₀` has a root `α` in the integral closure `E`
with `α ≡ a₀ mod 𝔪_E` (induction on the degree, `E` being local and closed under roots of monic
polynomials).  Let `μ` be its minimal polynomial (in `D[X]`, `D` normal).  Write
`μ̄ = (X - ā₀)^e · w̄` with `w̄(ā₀) ≠ 0`; then `w(α)` is a unit of the local ring `D[α] ⊆ E`, which
forces `(α - a₀)^e ∈ 𝔪 D[α]`, i.e. `μ̄ ∣ (X - ā₀)^e`, so `μ̄ = (X - ā₀)^e`.  As `μ̄ ∣ f̄` and `ā₀` is
simple, `e = 1`: `μ` is linear and `α ∈ D`.  No Galois theory or étale input is used.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing

universe u v

variable {D : Type u} [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [IsLocalRing D]
  {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [Algebra D Ω] [FaithfulSMul D Ω]

/-- Local subalgebras: an integral overring descends locality (subalgebra form). -/
theorem isLocalRing_of_le_of_forall_isIntegral {S T : Subalgebra D Ω} (h : S ≤ T)
    (hint : ∀ x ∈ T, IsIntegral S x) [IsLocalRing T] : IsLocalRing S := by
  let _ : Algebra S T := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : Algebra.IsIntegral S T := ⟨fun y => by
    let f : T →ₐ[S] Ω := { T.val with commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff f Subtype.val_injective).1 (hint y y.2)⟩
  exact isLocalRing_of_isIntegral (A := S) (B := T) (Subalgebra.inclusion_injective h)

variable (hE : IsLocalRing (integralClosure D Ω))
include hE

/-- Monic polynomials over the integral closure have roots there, near any residue root. -/
theorem exists_root_near (a : integralClosure D Ω) :
    ∀ (n : ℕ) (g : (integralClosure D Ω)[X]), g.Monic → g.natDegree = n →
      g.eval a ∈ maximalIdeal (integralClosure D Ω) →
      ∃ r : integralClosure D Ω, g.eval r = 0 ∧ a - r ∈ maximalIdeal (integralClosure D Ω) := by
  intro n
  induction n with
  | zero =>
    intro g hg hd ha
    rw [eq_one_of_monic_natDegree_zero hg hd, eval_one] at ha
    exact ((maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ ha isUnit_one)).elim
  | succ n ih =>
    intro g hg hd ha
    -- a root of `g` in `Ω` lies in the integral closure
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (g.map (algebraMap (integralClosure D Ω) Ω)) (by
      rw [degree_eq_natDegree (hg.map _).ne_zero, hg.natDegree_map, hd]; exact_mod_cast
        Nat.succ_ne_zero n)
    have hrE : IsIntegral (integralClosure D Ω) r := ⟨g, hg, by rwa [IsRoot, eval_map] at hr⟩
    have hrD : IsIntegral D r := isIntegral_trans r hrE
    set r' : integralClosure D Ω := ⟨r, hrD⟩
    have hgr : g.IsRoot r' := by
      apply Subtype.val_injective
      change ((algebraMap (integralClosure D Ω) Ω) (g.eval r')) = 0
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hr
    have hfac := mul_divByMonic_eq_iff_isRoot.2 hgr
    by_cases hmem : a - r' ∈ maximalIdeal (integralClosure D Ω)
    · exact ⟨r', hgr, hmem⟩
    have hq : (g /ₘ (X - C r')).Monic := (monic_X_sub_C r').of_mul_monic_left (by rw [hfac]; exact hg)
    have hqd : (g /ₘ (X - C r')).natDegree = n := by
      have := congrArg natDegree hfac
      rw [(monic_X_sub_C r').natDegree_mul hq, natDegree_X_sub_C, hd] at this
      omega
    have hqa : (g /ₘ (X - C r')).eval a ∈ maximalIdeal (integralClosure D Ω) := by
      rw [← hfac, eval_mul, eval_sub, eval_X, eval_C] at ha
      exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem ha).resolve_left hmem
    obtain ⟨s, hs, has⟩ := ih _ hq hqd hqa
    refine ⟨s, ?_, has⟩
    rw [← hfac, eval_mul, hs, mul_zero]

omit hE [IsDomain D] [IsIntegrallyClosed D] [IsLocalRing D] [IsAlgClosed Ω] [FaithfulSMul D Ω] in
theorem aeval_mem_of_sub_mem {B : Type v} [CommRing B] [Algebra D B] (M : Ideal B) (p : D[X])
    {b c : B} (hbc : c - b ∈ M) (hb : aeval b p = 0) : aeval c p ∈ M := by
  have h := Polynomial.sub_dvd_eval_sub c b (p.map (algebraMap D B))
  rw [eval_map_algebraMap, eval_map_algebraMap, hb, sub_zero] at h
  obtain ⟨d, hd⟩ := h
  rw [hd]; exact M.mul_mem_right _ hbc

/-- **Henselian criterion.** -/
theorem henselianLocalRing_of_isLocalRing_integralClosure : HenselianLocalRing D where
  is_henselian f hf a₀ h₁ h₂ := by
    set E := integralClosure D Ω
    have hcomap : (maximalIdeal E).comap (algebraMap D E) = maximalIdeal D :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal _)
    have hmE : ∀ x : D, algebraMap D E x ∈ maximalIdeal E ↔ x ∈ maximalIdeal D := fun x => by
      rw [← hcomap]; rfl
    -- a root `α ≡ a₀` in `E`
    obtain ⟨α, hα, hαa⟩ := exists_root_near hE (algebraMap D E a₀) f.natDegree (f.map (algebraMap D E))
      (hf.map _) (hf.natDegree_map _) (by
        rw [eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
        exact (hmE _).2 h₁)
    have hαE : aeval α f = 0 := by rwa [← eval_map_algebraMap]
    have hαΩ : aeval (α : Ω) f = 0 := by
      rw [← aeval_subalgebra_coe, hαE]; rfl
    have hint : IsIntegral D (α : Ω) := α.2
    set μ := minpoly D (α : Ω)
    have hμm : μ.Monic := minpoly.monic hint
    have hμf : μ ∣ f := minpoly.isIntegrallyClosed_dvd hint hαΩ
    have hμαE : aeval α μ = 0 := by
      apply Subtype.val_injective
      rw [aeval_subalgebra_coe]
      exact minpoly.aeval D _
    -- values at `a₀` modulo `𝔪`
    have hval : ∀ p : D[X], aeval α p = 0 → p.eval a₀ ∈ maximalIdeal D := fun p hp => by
      rw [← hmE, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      exact aeval_mem_of_sub_mem _ p hαa hp
    -- `μ̄ = (X - ā₀)^e w̄`
    set κ := ResidueField D
    set ā₀ := residue D a₀
    set μbar := μ.map (residue D)
    have hμbar : μbar.Monic := hμm.map _
    obtain ⟨wbar, hw, hwX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd μbar hμbar.ne_zero ā₀
    set e := μbar.rootMultiplicity ā₀
    have hwm : wbar.Monic := ((monic_X_sub_C ā₀).pow e).of_mul_monic_left (by rw [← hw]; exact hμbar)
    have hwlift : wbar ∈ lifts (residue D) := (lifts_iff_coeff_lifts _).2 fun _ =>
      residue_surjective _
    obtain ⟨w, hww, -, hwmo⟩ := lifts_and_natDegree_eq_and_monic hwlift hwm
    set Δ := μ - (X - C a₀) ^ e * w
    have hΔ : Δ.map (residue D) = 0 := by
      simp only [Δ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, hww]
      rw [← hw, sub_self]
    -- `D[α]` is local and `w(α)` is a unit there
    set Dα := Algebra.adjoin D {(α : Ω)}
    have hDαE : Dα ≤ E := Algebra.adjoin_le (Set.singleton_subset_iff.2 α.2)
    have hEint : ∀ x ∈ E, IsIntegral Dα x := fun x hx => IsIntegral.tower_top (A := Dα) hx
    have hDαloc : IsLocalRing Dα := isLocalRing_of_le_of_forall_isIntegral hDαE hEint
    have hwmem : aeval (α : Ω) w ∈ Dα := by
      have : aeval (α : Ω) w ∈ (aeval (α : Ω) : D[X] →ₐ[D] Ω).range := ⟨w, rfl⟩
      rwa [← Algebra.adjoin_singleton_eq_range_aeval] at this
    set s : Dα := ⟨aeval (α : Ω) w, hwmem⟩
    have hs : IsUnit s := by
      by_contra hns
      have hsm : s ∈ maximalIdeal Dα := (mem_maximalIdeal _).2 hns
      -- maximal ideal of `D[α]` lies under that of `E`
      have hcomapE : (maximalIdeal E).comap (Subalgebra.inclusion hDαE) = maximalIdeal Dα := by
        letI : Algebra Dα E := (Subalgebra.inclusion hDαE).toRingHom.toAlgebra
        have : Algebra.IsIntegral Dα E := ⟨fun y => by
          let φ : E →ₐ[Dα] Ω := { E.val with commutes' := fun _ => rfl }
          exact (isIntegral_algHom_iff φ Subtype.val_injective).1 (hEint y y.2)⟩
        exact IsLocalRing.eq_maximalIdeal
          (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Dα) (S := E) _)
      have hsE : (⟨aeval (α : Ω) w, hDαE s.2⟩ : E) ∈ maximalIdeal E := by
        rw [← hcomapE] at hsm; exact hsm
      have hsE' : aeval α w ∈ maximalIdeal E := by
        convert hsE using 1
        apply Subtype.val_injective
        exact aeval_subalgebra_coe w E α
      have hw0 : algebraMap D E (w.eval a₀) ∈ maximalIdeal E := by
        have := (maximalIdeal E).sub_mem hsE' (show aeval α w - algebraMap D E (w.eval a₀) ∈
            maximalIdeal E from by
          rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
          have h3 : aeval α w - aeval (algebraMap D E a₀) w ∈ maximalIdeal E := by
            have h4 := Polynomial.sub_dvd_eval_sub α (algebraMap D E a₀) (w.map (algebraMap D E))
            rw [eval_map_algebraMap, eval_map_algebraMap] at h4
            obtain ⟨d, hd⟩ := h4
            rw [hd]; refine (maximalIdeal E).mul_mem_right _ ?_
            rw [← neg_sub]; exact (maximalIdeal E).neg_mem hαa
          exact h3)
        simpa using this
      rw [hmE, ← residue_eq_zero_iff, ← Polynomial.eval₂_at_apply, ← eval_map, hww] at hw0
      exact hwX (dvd_iff_isRoot.2 hw0)
    obtain ⟨R₀, hR₀⟩ : ∃ R₀ : D[X], aeval (α : Ω) R₀ = ((hs.unit⁻¹ : Dαˣ) : Dα) := by
      have key : ∀ y : Dα, (y : Ω) ∈ (aeval (α : Ω) : D[X] →ₐ[D] Ω).range := fun y => by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
      exact key _
    have hsR : aeval (α : Ω) w * aeval (α : Ω) R₀ = 1 := by
      rw [hR₀]
      exact congrArg Subtype.val hs.mul_val_inv
    -- `(X - a₀)^e + Δ R₀` vanishes at `α`
    have hroot : aeval (α : Ω) ((X - C a₀) ^ e + Δ * R₀) = 0 := by
      have hμ0 : aeval (α : Ω) μ = 0 := minpoly.aeval D _
      have hΔ' : aeval (α : Ω) Δ = -(aeval (α : Ω) ((X - C a₀) ^ e) * aeval (α : Ω) w) := by
        simp only [Δ, map_sub, map_mul, hμ0, zero_sub]
      rw [map_add, map_mul, hΔ']
      linear_combination (-aeval (α : Ω) ((X - C a₀) ^ e)) * hsR
    have hdvd := minpoly.isIntegrallyClosed_dvd hint hroot
    have hdvd' : μbar ∣ (X - C ā₀) ^ e := by
      have := Polynomial.map_dvd (residue D) hdvd
      simpa [Polynomial.map_add, Polynomial.map_mul, hΔ] using this
    -- hence `w̄ = 1` and `deg μ = e`
    have hdeg : μ.natDegree = e := by
      have h1 := natDegree_le_of_dvd hdvd' ((monic_X_sub_C ā₀).pow e).ne_zero
      have h2 : μbar.natDegree = e + wbar.natDegree := by
        rw [hw, ((monic_X_sub_C ā₀).pow e).natDegree_mul hwm, natDegree_pow, natDegree_X_sub_C,
          mul_one]
      rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h1
      rw [← hμm.natDegree_map (residue D)]
      change μbar.natDegree = e
      omega
    -- `ā₀` is a simple root of `f̄`, so `e ≤ 1`
    have he : e ≤ 1 := by
      have hfb : (f.map (residue D)) ≠ 0 := (hf.map _).ne_zero
      have hdiv : (X - C ā₀) ^ e ∣ f.map (residue D) :=
        (Polynomial.pow_rootMultiplicity_dvd μbar ā₀).trans (Polynomial.map_dvd _ hμf)
      have hle := (le_rootMultiplicity_iff hfb).2 hdiv
      by_contra hlt
      have h3 := (one_lt_rootMultiplicity_iff_isRoot hfb (t := ā₀)).1 (by omega)
      have h4 := h3.2
      rw [derivative_map, IsRoot, eval_map, eval₂_at_apply, residue_eq_zero_iff] at h4
      exact (mem_maximalIdeal _).1 h4 h₂
    -- `μ` is linear, so `α ∈ D`
    have h1 : μ.natDegree = 1 := by
      have h0 : 0 < μ.natDegree := minpoly.natDegree_pos hint
      rw [hdeg] at h0 ⊢
      omega
    set c := -μ.coeff 0
    have hμX := hμm.eq_X_add_C h1
    have hαc : (α : Ω) = algebraMap D Ω c := by
      have h0 : aeval (α : Ω) μ = 0 := minpoly.aeval D _
      rw [hμX, map_add, aeval_X, aeval_C] at h0
      rw [map_neg]; linear_combination h0
    have hαcE : α = algebraMap D E c := Subtype.val_injective hαc
    refine ⟨c, ?_, ?_⟩
    · apply FaithfulSMul.algebraMap_injective D Ω
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ← hαc]
      exact hαΩ
    · have : a₀ - c ∈ maximalIdeal D := by
        rw [← hmE, map_sub, ← hαcE]; exact hαa
      rw [← neg_sub]; exact (maximalIdeal D).neg_mem this

end StableAdams.HenselianJoin
