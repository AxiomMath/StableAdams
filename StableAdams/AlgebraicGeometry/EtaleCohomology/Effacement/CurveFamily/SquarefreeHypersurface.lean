/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.RootSetCovering
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.SeparableModel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Squarefree separable hypersurfaces containing a prescribed zero set

The global covering and conductor hypotheses of the Serre criteria (`hcovB`, `hidB`) need a hypersurface
`H` whose zero set contains a prescribed zero set exactly, not just up to a base factor.

* **`exists_sqfree_cover`**: every nonzero `e ∈ ℂ[x₀, y]` has a squarefree `H ≠ 0` with `lc_{x₀}(H) · discX H ≠ 0`
  and `V(e) ⊆ V(H)`.

Construction: `H = r · w`, where:
* `w` is the primitive part of the separable model of `e`;
* `r` is the radical, in `ℂ[y]`, of the base factor times the content.

The radical has the same zero set as the base factor, and it is squarefree. A square factor `x²` of `r · w` has
unit image over the fraction field, so `x = C s`. Then `s² ∣ content(r · w) = r`, so `s` is a unit. The discriminant
is `r^{2 deg w - 1} · discX w ≠ 0`. `x₀` and the base are unchanged.
-/

noncomputable section

open Polynomial UniqueFactorizationMonoid

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ}

/-- **Every nonzero `e ∈ ℂ[x₀, y]` lies under a squarefree separable hypersurface.** -/
theorem exists_sqfree_cover (e : MvPolynomial (Fin (m' + 1)) ℂ) (he : e ≠ 0) :
    ∃ H : MvPolynomial (Fin (m' + 1)) ℂ, H ≠ 0 ∧ Squarefree H ∧ lcX H * discX H ≠ 0 ∧
      ∀ z : Fin (m' + 1) → ℂ, MvPolynomial.eval z e = 0 → MvPolynomial.eval z H = 0 := by
  classical
  set R := MvPolynomial (Fin m') ℂ
  let : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid : StrongNormalizationMonoid R).toNormalizationMonoid
  let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  set F := FractionRing R
  set ι := algebraMap R F with hι
  have hιi : Function.Injective ι := IsFractionRing.injective R F
  set eq := MvPolynomial.finSuccEquiv ℂ m'
  obtain ⟨K, b, hb, hld, hsub⟩ := exists_sep_model e he
  set P := eq K with hP
  have hlcP : P.leadingCoeff ≠ 0 := left_ne_zero_of_mul hld
  have hP0 : P ≠ 0 := leadingCoeff_ne_zero.1 hlcP
  have hdP : resultant P (derivative P) ≠ 0 := right_ne_zero_of_mul hld
  -- separability over the fraction field
  have hsepOf : ∀ Q : R[X], Q ≠ 0 → resultant Q (derivative Q) ≠ 0 → (Q.map ι).Separable := fun Q hQ0 hQd => by
    have hQF0 : Q.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hιi).2 hQ0
    have hres : resultant (Q.map ι) (derivative (Q.map ι)) ≠ 0 := by
      intro h0
      apply hQd
      apply hιi
      rw [map_zero, ← h0, derivative_map]
      change ι (resultant Q (derivative Q) Q.natDegree (derivative Q).natDegree) =
        resultant (Q.map ι) ((derivative Q).map ι) (Q.map ι).natDegree ((derivative Q).map ι).natDegree
      rw [natDegree_map_eq_of_injective hιi, natDegree_map_eq_of_injective hιi, resultant_map_map]
    have := (resultant_eq_zero_iff (f := Q.map ι) (g := derivative (Q.map ι))).not.1 hres
    exact not_not.1 fun hcop => this ⟨Or.inl hQF0, hcop⟩
  have hPsep := hsepOf P hP0 hdP
  -- primitive part and content
  set w := P.primPart with hw
  set c := P.content with hc
  have hPcw : P = C c * w := P.eq_C_content_mul_primPart
  have hc0 : c ≠ 0 := fun h => hP0 (by rw [hPcw, h, C_0, zero_mul])
  have hw0 : w ≠ 0 := P.primPart_ne_zero
  have hwprim : w.IsPrimitive := P.isPrimitive_primPart
  have hιc : ι c ≠ 0 := (map_ne_zero_iff _ hιi).2 hc0
  have hwF : w.map ι = C (ι c)⁻¹ * P.map ι := by
    rw [hPcw, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hιc, C_1, one_mul]
  have hwsep : (w.map ι).Separable := by
    rw [hwF]
    exact hPsep.unit_mul (isUnit_C.2 (inv_ne_zero hιc).isUnit)
  -- the radical of the base factor
  set r := radical (b * c) with hr
  have hr0 : r ≠ 0 := radical_ne_zero
  have hrsq : Squarefree r := squarefree_radical
  obtain ⟨n, hn⟩ := exists_dvd_radical_self_pow (mul_ne_zero hb hc0)
  have hιr : ι r ≠ 0 := (map_ne_zero_iff _ hιi).2 hr0
  set Q : R[X] := C r * w with hQ
  have hQ0 : Q ≠ 0 := mul_ne_zero (C_ne_zero.2 hr0) hw0
  -- separability and discriminant of `Q`
  have hQF : Q.map ι = C (ι r) * w.map ι := by rw [hQ, Polynomial.map_mul, Polynomial.map_C]
  have hQsep : (Q.map ι).Separable := by
    rw [hQF]; exact hwsep.unit_mul (isUnit_C.2 (Ne.isUnit hιr))
  have hQd : resultant Q (derivative Q) ≠ 0 := by
    intro h0
    have hcop : IsCoprime (Q.map ι) (derivative (Q.map ι)) := hQsep
    apply resultant_ne_zero _ _ hcop
    rw [derivative_map]
    change resultant (Q.map ι) ((derivative Q).map ι) (Q.map ι).natDegree ((derivative Q).map ι).natDegree = 0
    rw [natDegree_map_eq_of_injective hιi, natDegree_map_eq_of_injective hιi, resultant_map_map, h0, map_zero]
  -- squarefreeness of `Q`
  have hQsq : Squarefree Q := by
    intro x hx
    have hxF : IsUnit (x.map ι) := hQsep.squarefree (x.map ι) (by
      rw [← Polynomial.map_mul]; exact Polynomial.map_dvd ι hx)
    have hdeg : x.natDegree = 0 := by
      rw [← natDegree_map_eq_of_injective hιi]
      exact natDegree_eq_zero_of_isUnit hxF
    obtain ⟨s, rfl⟩ := natDegree_eq_zero.1 hdeg
    -- `C p` divides only constants and multiples of `w` through its constant factor
    have hCdiv : ∀ p t : R, C p ∣ C t → p ∣ t := fun p t ⟨k, hk⟩ =>
      ⟨k.coeff 0, by simpa using congrArg (fun q : R[X] => q.coeff 0) hk⟩
    by_contra hsu
    have hsu' : ¬ IsUnit s := fun h => hsu (isUnit_C.2 h)
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hQ0
      simpa using hx
    obtain ⟨p, hpI, hps⟩ := WfDvdMonoid.exists_irreducible_factor hsu' hs0
    have hpP : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpI
    have hCp : Prime (C p) := Polynomial.prime_C_iff.2 hpP
    have hpp : C p * C p ∣ C r * w :=
      dvd_trans (mul_dvd_mul (map_dvd C hps) (map_dvd C hps)) hx
    rcases hCp.2.2 _ _ (dvd_trans (dvd_mul_right _ _) hpp) with h | h
    · obtain ⟨r₁, hr₁⟩ := hCdiv p r h
      have h2 : C p ∣ C r₁ * w := by
        have h3 : C p * C p ∣ C p * (C r₁ * w) := by
          have h5 : C r * w = C p * (C r₁ * w) := by rw [hr₁, C_mul, mul_assoc]
          rw [← h5]; exact hpp
        exact (mul_dvd_mul_iff_left hCp.ne_zero).1 h3
      rcases hCp.2.2 _ _ h2 with h4 | h4
      · obtain ⟨r₂, hr₂⟩ := hCdiv p r₁ h4
        exact hpP.not_isUnit (hrsq p ⟨r₂, by rw [hr₁, hr₂]; ring⟩)
      · exact hpP.not_isUnit (hwprim p h4)
    · exact hpP.not_isUnit (hwprim p h)
  refine ⟨eq.symm Q, fun h => hQ0 (by simpa using congrArg eq h), ?_, ?_, fun z hz => ?_⟩
  · intro x hx
    have h1 : eq x * eq x ∣ Q := by
      have := map_dvd eq.toRingEquiv.toRingHom hx
      simpa using this
    have h2 := hQsq (eq x) h1
    have h3 := h2.map eq.symm.toRingEquiv.toRingHom
    simpa using h3
  · change (eq (eq.symm Q)).leadingCoeff * resultant (eq (eq.symm Q)) (derivative (eq (eq.symm Q))) ≠ 0
    rw [AlgEquiv.apply_symm_apply]
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hQ0) hQd
  · -- evaluation at `z = (t, y)`
    let ψ : R[X] →+* ℂ :=
      (Polynomial.evalRingHom (z 0)).comp (Polynomial.mapRingHom (MvPolynomial.eval (Fin.tail z)))
    have hψ : ∀ q : R[X], ψ q = MvPolynomial.eval z (eq.symm q) := fun q => by
      change (q.map (MvPolynomial.eval (Fin.tail z))).eval (z 0) = _
      conv_rhs => rw [← Fin.cons_self_tail z, MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]
    have hψC : ∀ s : R, ψ (C s) = MvPolynomial.eval (Fin.tail z) s := fun s => by
      change ((C s).map (MvPolynomial.eval (Fin.tail z))).eval (z 0) = _
      rw [Polynomial.map_C, eval_C]
    have h1 := hsub z hz
    rw [map_mul, MvPolynomial.eval_rename] at h1
    have hK : MvPolynomial.eval z K = ψ (C c) * ψ w := by
      rw [← map_mul, ← hPcw, hψ, hP, AlgEquiv.symm_apply_apply]
    rw [hK, hψC] at h1
    change MvPolynomial.eval (Fin.tail z) b * (MvPolynomial.eval (Fin.tail z) c * ψ w) = 0 at h1
    have hbc : MvPolynomial.eval (Fin.tail z) (b * c) * ψ w = 0 := by rw [map_mul, mul_assoc]; exact h1
    rw [← hψ, hQ, map_mul, hψC]
    rcases mul_eq_zero.1 hbc with h | h
    · have hrn : MvPolynomial.eval (Fin.tail z) r ^ n = 0 := by
        obtain ⟨k, hk⟩ := hn
        rw [← map_pow, hk, map_mul, h, zero_mul]
      have hn0 : n ≠ 0 := fun hn0 => by simp [hn0] at hrn
      rw [pow_eq_zero_iff hn0] at hrn
      rw [hrn, zero_mul]
    · rw [h, mul_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
