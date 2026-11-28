/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.NoetherPosition
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A polynomial avoiding the components of a hypersurface has nonzero resultant in the curve coordinate

`branch_locInj_generic` separates the branch points of a finite family over a squarefree `H` by their
full coordinates, off `{g = 0}`, where `g ∈ ℂ[x₀, y]` lies in no minimal prime of `(H)`. To pass to separation by the
base coordinate without Noether position, the set `V(H) ∩ V(g)` has to be removed by a base polynomial. This file
shows that the `x₀`-resultant does it:

* `span_mem_minimalPrimes_of_squarefree`: for squarefree `H` and a prime `p ∣ H`, `(p)` is a minimal prime of `(H)`;
* `isPrimitive_of_prime`: a prime polynomial of positive degree is primitive;
* **`resultant_ne_zero_of_avoid`**: for squarefree `H ≠ 0` and `g` outside every minimal prime of `(H)`,
  `Res_{x₀}(H, g) ≠ 0` in `ℂ[y]`;
* **`eval_ne_zero_of_resultant`**: where `lc_{x₀}(H)(y) ≠ 0` and `Res_{x₀}(H, g)(y) ≠ 0`, no zero `(t, y)` of `H` is a
  zero of `g`.

Proof of the main statement: suppose the images of `H`, `g` over the fraction field of `ℂ[y]` have a common
irreducible factor. Clearing denominators gives a prime factor `p ∈ ℂ[y][x₀]` of positive degree, which divides `H`
and `g` by Gauss's lemma. Then `g ∈ (p)`, and `(p)` is a minimal prime of `(H)`.
-/

noncomputable section

open Polynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- For squarefree `H` and a prime `p ∣ H`, `(p)` is a minimal prime over `(H)`. -/
lemma span_mem_minimalPrimes_of_squarefree {R : Type*} [CommRing R] {H p : R} (hH : Squarefree H)
    (hp : Prime p) (hpH : p ∣ H) : Ideal.span {p} ∈ (Ideal.span {H}).minimalPrimes := by
  refine ⟨⟨(Ideal.span_singleton_prime hp.ne_zero).2 hp, Ideal.span_singleton_le_span_singleton.2 hpH⟩,
    fun P hP hPp => ?_⟩
  obtain ⟨w, rfl⟩ := hpH
  have hHP : p * w ∈ P := hP.2 (Ideal.mem_span_singleton_self _)
  rcases hP.1.mem_or_mem hHP with h | h
  · exact (Ideal.span_singleton_le_iff_mem _).2 h
  · exfalso
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 (hPp h)
    exact hp.not_isUnit (hH p ⟨v, by ring⟩)

/-- A prime polynomial of positive degree over a domain is primitive. -/
lemma isPrimitive_of_prime {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : Prime p)
    (hdeg : p.natDegree ≠ 0) : p.IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  rcases hp.2.2 (C r) q (hq ▸ dvd_refl p) with h | h
  · exfalso
    by_cases hr0 : r = 0
    · rw [hr0, C_0, zero_mul] at hq
      exact hp.ne_zero hq
    · have := natDegree_le_of_dvd h (C_ne_zero.2 hr0)
      rw [natDegree_C] at this
      exact hdeg (Nat.le_zero.1 this)
  · obtain ⟨s, hs⟩ := h
    have h1 : p * 1 = p * (C r * s) := by
      rw [mul_one]
      nth_rewrite 1 [hq]
      rw [hs]
      ring
    have h2 := mul_left_cancel₀ hp.ne_zero h1
    exact isUnit_C.1 (isUnit_iff_exists_inv.2 ⟨s, h2.symm⟩)

variable {m' : ℕ}

/-- **A polynomial outside every component of a squarefree hypersurface has nonzero `x₀`-resultant with it.** -/
theorem resultant_ne_zero_of_avoid {H g : MvPolynomial (Fin (m' + 1)) ℂ} (hH0 : H ≠ 0) (hsq : Squarefree H)
    (hg : ∀ P ∈ (Ideal.span {H}).minimalPrimes, g ∉ P) :
    resultant (MvPolynomial.finSuccEquiv ℂ m' H) (MvPolynomial.finSuccEquiv ℂ m' g) ≠ 0 := by
  classical
  set R := MvPolynomial (Fin m') ℂ
  set F := FractionRing R
  set ι := algebraMap R F with hι
  have hιi : Function.Injective ι := IsFractionRing.injective R F
  set e := MvPolynomial.finSuccEquiv ℂ m'
  have hPH0 : (e H).map ι ≠ 0 :=
    (Polynomial.map_ne_zero_iff hιi).2 fun h => hH0 (e.injective (h.trans (map_zero _).symm))
  have : IsPrincipalIdealRing F[X] := EuclideanDomain.instIsPrincipalIdealRing (R := F[X])
  have hcop : IsCoprime ((e H).map ι) ((e g).map ι) := by
    refine isCoprime_of_irreducible_dvd (fun h => hPH0 h.1) fun z hz hzH hzg => ?_
    obtain ⟨β, hβM, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) z
    set w := IsLocalization.integerNormalization (nonZeroDivisors R) z
    have hβ0 : ι β ≠ 0 := (map_ne_zero_iff _ hιi).2 (nonZeroDivisors.ne_zero hβM)
    have hwF : w.map ι = C (ι β) * z := by rw [hβ, Algebra.smul_def, Polynomial.algebraMap_apply]
    have hw0 : w ≠ 0 := fun h => by
      have : C (ι β) * z = 0 := by rw [← hwF, h, Polynomial.map_zero]
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hβ0 (C_eq_zero.1 h1)
      · exact hz.ne_zero h1
    -- a prime factor of `w` whose image is not a unit
    have key : ∀ x : R[X], x ≠ 0 → (∀ p : R[X], Prime p → p ∣ x → IsUnit (p.map ι)) → IsUnit (x.map ι) := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx => intro _ _; exact hx.map (mapRingHom ι)
      | h₃ a p ha hp ih =>
        intro _ hall
        rw [Polynomial.map_mul]
        exact (hall p hp (dvd_mul_right p a)).mul
          (ih ha fun q hq hqa => hall q hq (dvd_mul_of_dvd_right hqa p))
    have hwnu : ¬ IsUnit (w.map ι) := fun hu => by
      rw [hwF] at hu
      exact hz.not_isUnit (isUnit_of_mul_isUnit_right hu)
    obtain ⟨p, hp, hpw, hpnu⟩ : ∃ p : R[X], Prime p ∧ p ∣ w ∧ ¬ IsUnit (p.map ι) := by
      by_contra hcon
      exact hwnu (key w hw0 fun p hp hpw => by
        by_contra hnu
        exact hcon ⟨p, hp, hpw, hnu⟩)
    have hdeg : p.natDegree ≠ 0 := fun h0 => by
      rw [natDegree_eq_zero] at h0
      obtain ⟨r, rfl⟩ := h0
      apply hpnu
      rw [Polynomial.map_C]
      refine isUnit_C.2 (Ne.isUnit ?_)
      rw [map_ne_zero_iff _ hιi]
      rintro rfl
      exact hp.ne_zero C_0
    have hprim := isPrimitive_of_prime hp hdeg
    -- `p` divides `z` over `F`, hence `H` and `g`
    have hpz : p.map ι ∣ z := by
      have h1 : p.map ι ∣ C (ι β) * z := hwF ▸ Polynomial.map_dvd ι hpw
      exact (IsUnit.dvd_mul_left (isUnit_C.2 (Ne.isUnit hβ0))).1 h1
    have hpH : p ∣ e H := hprim.dvd_of_fraction_map_dvd_fraction_map (hpz.trans hzH)
    have hpg : p ∣ e g := hprim.dvd_of_fraction_map_dvd_fraction_map (hpz.trans hzg)
    -- transport to `ℂ[x₀, y]`
    have hp' : Prime (e.symm p) := (MulEquiv.prime_iff e.symm).2 hp
    have hpH' : e.symm p ∣ H := by
      have := map_dvd e.symm.toRingEquiv.toRingHom hpH
      simpa using this
    have hpg' : e.symm p ∣ g := by
      have := map_dvd e.symm.toRingEquiv.toRingHom hpg
      simpa using this
    exact hg _ (span_mem_minimalPrimes_of_squarefree hsq hp' hpH') (Ideal.mem_span_singleton.2 hpg')
  have hres : resultant ((e H).map ι) ((e g).map ι) ≠ 0 := resultant_ne_zero _ _ hcop
  intro h0
  apply hres
  change resultant ((e H).map ι) ((e g).map ι) ((e H).map ι).natDegree ((e g).map ι).natDegree = 0
  rw [natDegree_map_eq_of_injective hιi, natDegree_map_eq_of_injective hιi, resultant_map_map]
  change ι (resultant (e H) (e g)) = 0
  rw [h0, map_zero]

/-- **Where the leading coefficient and the resultant do not vanish, `H` and `g` have no common zero.** -/
theorem eval_ne_zero_of_resultant (H g : MvPolynomial (Fin (m' + 1)) ℂ) (y : Fin m' → ℂ)
    (hlc : MvPolynomial.eval y (lcX H) ≠ 0)
    (hres : MvPolynomial.eval y
      (resultant (MvPolynomial.finSuccEquiv ℂ m' H) (MvPolynomial.finSuccEquiv ℂ m' g)) ≠ 0)
    (t : ℂ) (hH : MvPolynomial.eval (Fin.cons t y : Fin (m' + 1) → ℂ) H = 0) :
    MvPolynomial.eval (Fin.cons t y : Fin (m' + 1) → ℂ) g ≠ 0 := by
  intro hg
  set PH := MvPolynomial.finSuccEquiv ℂ m' H
  set Pg := MvPolynomial.finSuccEquiv ℂ m' g
  set ψ : (MvPolynomial (Fin m') ℂ)[X] →+* ℂ :=
    (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (MvPolynomial.eval y))
  have hψ : ∀ f : MvPolynomial (Fin (m' + 1)) ℂ,
      ψ (MvPolynomial.finSuccEquiv ℂ m' f) = MvPolynomial.eval (Fin.cons t y : Fin (m' + 1) → ℂ) f := fun f => by
    change ((MvPolynomial.finSuccEquiv ℂ m' f).map (MvPolynomial.eval y)).eval t = _
    rw [MvPolynomial.eval_eq_eval_mv_eval']
  by_cases hd : PH.natDegree = 0
  · -- `H` does not involve `x₀`: its value is the leading coefficient
    apply hlc
    obtain ⟨r, hr⟩ := natDegree_eq_zero.1 hd
    have h1 : lcX H = r := by
      change PH.leadingCoeff = r
      rw [← hr, leadingCoeff_C]
    rw [h1]
    have h2 : ψ PH = MvPolynomial.eval (Fin.cons t y : Fin (m' + 1) → ℂ) H := hψ H
    rw [← hr, hH] at h2
    change ((C r).map (MvPolynomial.eval y)).eval t = 0 at h2
    rwa [Polynomial.map_C, eval_C] at h2
  · obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant PH Pg le_rfl le_rfl (Or.inl hd)
    apply hres
    have h3 := congrArg ψ hab
    rw [map_add, map_mul, map_mul, hψ H, hψ g, hH, hg, zero_mul, zero_mul, add_zero] at h3
    change 0 = ((C (resultant PH Pg)).map (MvPolynomial.eval y)).eval t at h3
    rw [Polynomial.map_C, eval_C] at h3
    exact h3.symm

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
