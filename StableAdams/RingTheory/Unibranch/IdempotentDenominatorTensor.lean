module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import StableAdams.RingTheory.Unibranch.IdempotentDenominator
import StableAdams.RingTheory.Unibranch.MonogenicBaseChange
import StableAdams.RingTheory.Etale.FiberCount.GenericCount
import StableAdams.RingTheory.Etale.FiberCount.NormalBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Idempotent denominators in `O ⊗_A B` reduce to the resultant

Let `A` be an integrally closed domain over `ℂ` and `B` a domain that is a finite torsion-free
`A`-algebra. Let `O` be a flat `A`-algebra that is an integrally closed domain, and
`T = O ⊗_A B`.

**`exists_resultant_smul_eq_tensor`**: there is `r ∈ A∖0` (the resultant of the minimal
polynomial of a primitive element and its derivative) with the following property. If `ρ ∈ O∖0` and
`s ∈ T` satisfy `s² = ρ s`, then `r s = ρ x` for some `x ∈ T` with `x² = r x`. Thus `s/ρ = x/r`,
and the denominator `ρ ∈ O` is traded for `r ∈ A`.
-/

noncomputable section

open Polynomial TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

attribute [local instance] FractionRing.liftAlgebra

variable {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [IsIntegrallyClosed A]
  [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Module.Finite A B] [FaithfulSMul A B]
  {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Algebra A O] [Module.Flat A O]

set_option maxHeartbeats 1600000 in
/-- **Idempotent denominators reduce to the resultant.** -/
theorem exists_resultant_smul_eq_tensor (hinjO : Function.Injective (algebraMap A O)) :
    ∃ r : A, r ≠ 0 ∧ ∀ (ρ : O), ρ ≠ 0 → ∀ s : O ⊗[A] B, s * s = ρ • s →
      ∃ x : O ⊗[A] B, algebraMap A O r • s = ρ • x ∧ x * x = algebraMap A O r • x := by
  classical
  obtain ⟨c, hdeg⟩ := Artin.exists_primitive (A := A) (C := B)
  have hcint : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  set μ := minpoly A c with hμdef
  have hμ : μ.Monic := minpoly.monic hcint
  have hpos : 0 < Module.finrank (FractionRing A) (FractionRing B) := Module.finrank_pos
  obtain ⟨pp, qq, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant μ (derivative μ) le_rfl le_rfl
    (Or.inl (by omega))
  set r := μ.resultant (derivative μ) with hrdef
  have hr : r ≠ 0 := Artin.resultant_ne_zero_of_primitive c
  have hb := Artin.exists_aeval_eq_pow_mul c hdeg hpq
  set d' := Module.finrank (FractionRing A) (FractionRing B)
  have hinjAC : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  refine ⟨r, hr, fun ρ hρ s hs => ?_⟩
  set rO := algebraMap A O r
  set θ : O ⊗[A] B := (1 : O) ⊗ₜ[A] c
  set μO := μ.map (algebraMap A O)
  have hμO : μO.Monic := hμ.map _
  have hμc : aeval c μ = 0 := minpoly.aeval A c
  have hθμ : aeval θ μO = 0 := by
    have : aeval θ μO = Algebra.TensorProduct.includeRight (R := A) (A := O) (aeval c μ) := by
      rw [aeval_map_algebraMap, ← aeval_algHom_apply]
      rfl
    rw [this, hμc, map_zero]
  have hind : ∀ Q : A[X], Q.natDegree < μ.natDegree → aeval c Q = 0 → Q = 0 := by
    intro Q hQ h0
    exact Polynomial.eq_zero_of_dvd_of_natDegree_lt (minpoly.isIntegrallyClosed_dvd hcint h0) hQ
  have hker : ∀ q : O[X], aeval θ q = 0 → μO ∣ q := fun q hq =>
    dvd_of_aeval_tmul_eq_zero hμ hμc hind hq
  have hpqO : μO * pp.map (algebraMap A O) + derivative μO * qq.map (algebraMap A O) = C rO := by
    have := congrArg (Polynomial.map (algebraMap A O)) hpq
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at this
    rw [derivative_map]
    exact this
  have hrO : rO ≠ 0 := (map_ne_zero_iff _ hinjO).2 hr
  -- `r^{d'} T ⊆ O[θ]`
  have hk : ∀ t : O ⊗[A] B, ∃ Q : O[X], aeval θ Q = rO ^ d' • t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul o b =>
      obtain ⟨P, hP⟩ := hb b
      refine ⟨C o * P.map (algebraMap A O), ?_⟩
      have h1 : aeval θ P = (1 : O) ⊗ₜ[A] aeval c P :=
        aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := A) (A := O) (B := B)) c P
      rw [map_mul, aeval_C, aeval_map_algebraMap, h1, hP, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self,
        RingHom.id_apply, ← map_pow, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', ← map_pow, algebraMap_smul]
    | add x y hx hy =>
      obtain ⟨Q₁, h₁⟩ := hx
      obtain ⟨Q₂, h₂⟩ := hy
      exact ⟨Q₁ + Q₂, by rw [map_add, h₁, h₂, smul_add]⟩
  -- `T` has no `O`-torsion
  have hrd : Function.Injective fun t : O ⊗[A] B => (r ^ d') • t := by
    refine injective_smul_tensor (r ^ d') fun b₁ b₂ h => ?_
    have h' : algebraMap A B (r ^ d') * b₁ = algebraMap A B (r ^ d') * b₂ := by
      simpa [Algebra.smul_def] using h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ hinjAC).2 (pow_ne_zero _ hr)) h'
  have htf : ∀ u : O, u ≠ 0 → ∀ t : O ⊗[A] B, u • t = 0 → t = 0 := by
    intro u hu t ht
    obtain ⟨Q, hQ⟩ := hk t
    have h1 : aeval θ (C u * Q) = 0 := by
      rw [map_mul, aeval_C, hQ, ← Algebra.smul_def, smul_comm, ht, smul_zero]
    have h2 : μO ∣ Q := by
      have hd := hker _ h1
      rw [← modByMonic_eq_zero_iff_dvd hμO] at hd ⊢
      rw [← smul_eq_C_mul, smul_modByMonic] at hd
      exact (smul_eq_zero.1 hd).resolve_left hu
    obtain ⟨H, hH⟩ := h2
    have h3 : rO ^ d' • t = 0 := by rw [← hQ, hH, map_mul, hθμ, zero_mul]
    have h4 : (r ^ d') • t = 0 := by
      rw [← h3, ← map_pow, algebraMap_smul]
    exact hrd (show (r ^ d') • t = (r ^ d') • (0 : O ⊗[A] B) by rw [h4, smul_zero])
  obtain ⟨w, hw⟩ := exists_resultant_mul_eq htf hμO hθμ hker hrO hpqO hk hρ hs
  refine ⟨aeval θ w, hw, ?_⟩
  -- `x² = r x`
  set x := aeval θ w
  rw [← sub_eq_zero]
  apply htf (ρ * ρ) (mul_ne_zero hρ hρ)
  have e1 : (ρ * ρ) • (x * x) = (rO * rO) • (s * s) := by
    rw [← smul_mul_smul_comm, ← hw, smul_mul_smul_comm]
  have e2 : (ρ * ρ) • (rO • x) = (rO * rO) • (ρ • s) := by
    rw [smul_smul, show ρ * ρ * rO = rO * ρ * ρ by ring, ← smul_smul (rO * ρ) ρ x, ← hw,
      smul_smul, smul_smul, show rO * ρ * rO = rO * rO * ρ by ring]
  rw [smul_sub, e1, e2, hs, sub_self]


end AnalyticNormal

end StableAdams.EtaleHomotopyType
