/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Henselian.IdempotentLiftFree

@[expose] public section

/-!
# Lifting idempotents in finite algebras over henselian local rings

Let `R` be a henselian local ring with maximal ideal `𝔪` and `A` a finite `R`-algebra. Every `c ∈ A` that is
idempotent modulo `𝔪A` is congruent modulo `𝔪A` to an idempotent of `A`.

* `repr_mem_of_mem_map`, `mem_map_of_repr_mem`, **`exists_idempotent_lift'`**: the finite free case in
  ideal form;
* `eval₂_idempotent`: `p(e) = p(0)(1 - e) + p(1) e` at an idempotent `e`;
* **`exists_idempotent_lift_finite`**: the finite case. A monic `f` with `f(c) = 0` is split modulo `𝔪` as
  `(X - 1)^b h` with `h(1) ≠ 0`; the Bézout idempotent `q ≡ 1 mod (X - 1)^b`, `q ≡ 0 mod h` is lifted in the free
  algebra `R[X]/(f)` and mapped to `A`.
-/

noncomputable section

open Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section free

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D] {N : ℕ} (b : Module.Basis (Fin N) R D)

lemma repr_mem_of_mem_map [IsLocalRing R] {x : D} (hx : x ∈ Ideal.map (algebraMap R D) (maximalIdeal R)) :
    ∀ j : Fin N, b.repr x j ∈ maximalIdeal R := by
  refine Submodule.span_induction (p := fun x _ => ∀ j : Fin N, b.repr x j ∈ maximalIdeal R) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, hr, rfl⟩ j
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  · intro j; simp
  · intro x y _ _ hx hy j
    rw [map_add, Finsupp.add_apply]
    exact Ideal.add_mem _ (hx j) (hy j)
  · intro a x _ hx j
    rw [smul_eq_mul, ← b.sum_repr x, Finset.mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (hx k)

lemma mem_map_of_repr_mem [IsLocalRing R] {x : D} (h : ∀ j, b.repr x j ∈ maximalIdeal R) :
    x ∈ Ideal.map (algebraMap R D) (maximalIdeal R) := by
  rw [← b.sum_repr x]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h j))

include b in
/-- **Idempotent lifting in finite free algebras, ideal form.** -/
theorem exists_idempotent_lift' [HenselianLocalRing R] (c : D)
    (hc : c * c - c ∈ Ideal.map (algebraMap R D) (maximalIdeal R)) :
    ∃ e : D, e * e = e ∧ e - c ∈ Ideal.map (algebraMap R D) (maximalIdeal R) := by
  obtain ⟨e, he, hres⟩ := exists_idempotent_lift b c (repr_mem_of_mem_map b hc)
  refine ⟨e, he, mem_map_of_repr_mem b fun j => ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← residue_eq_zero_iff, map_sub, hres j, sub_self]

end free

section finite

variable {R : Type} [CommRing R]

/-- **Polynomials at an idempotent**: `p(e) = p(0)(1 - e) + p(1) e`. -/
lemma eval₂_idempotent {S : Type} [CommRing S] (φ : R →+* S) {e : S} (he : e * e = e) (p : R[X]) :
    p.eval₂ φ e = φ (p.eval 0) * (1 - e) + φ (p.eval 1) * e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, hp, hq, eval_add, eval_add, map_add, map_add]; ring
  | monomial n a =>
    cases n with
    | zero => simp only [eval₂_monomial, eval_monomial, pow_zero, mul_one]; ring
    | succ n =>
      have hpow : e ^ (n + 1) = e := IsIdempotentElem.pow_succ_eq n he
      simp only [eval₂_monomial, eval_monomial, one_pow, mul_one, zero_pow (Nat.succ_ne_zero n), mul_zero,
        map_zero, zero_mul, zero_add, hpow]

variable [HenselianLocalRing R] {A : Type} [CommRing A] [Algebra R A] [Module.Finite R A]

set_option maxHeartbeats 800000 in
/-- **Idempotents lift in finite algebras over henselian local rings.** -/
theorem exists_idempotent_lift_finite (c : A)
    (hc : c * c - c ∈ Ideal.map (algebraMap R A) (maximalIdeal R)) :
    ∃ e : A, e * e = e ∧ e - c ∈ Ideal.map (algebraMap R A) (maximalIdeal R) := by
  set I := Ideal.map (algebraMap R A) (maximalIdeal R) with hI
  obtain ⟨f, hfm, hf⟩ := Algebra.IsIntegral.isIntegral (R := R) c
  let φ : R →+* A ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap R A)
  have hφ : ∀ r ∈ maximalIdeal R, φ r = 0 := fun r hr =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)
  have hφu : ∀ r : R, residue R r ≠ 0 → IsUnit (φ r) := fun r hr =>
    ((residue_ne_zero_iff_isUnit r).1 hr).map φ
  set ē := Ideal.Quotient.mk I c with hē
  have he : ē * ē = ē := by
    rw [← sub_eq_zero, hē, ← map_mul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hc
  have hfe : φ (f.eval 0) * (1 - ē) + φ (f.eval 1) * ē = 0 := by
    rw [← eval₂_idempotent φ he f]
    change f.eval₂ ((Ideal.Quotient.mk I).comp (algebraMap R A)) (Ideal.Quotient.mk I c) = 0
    rw [← Polynomial.hom_eval₂, hf, map_zero]
  have h1 : φ (f.eval 1) * ē = 0 := by
    linear_combination ē * hfe + (φ (f.eval 0) - φ (f.eval 1)) * he
  have h0 : φ (f.eval 0) * (1 - ē) = 0 := by
    linear_combination (1 - ē) * hfe - (φ (f.eval 0) - φ (f.eval 1)) * he
  by_cases hA : residue R (f.eval 1) ≠ 0
  · refine ⟨0, by simp, ?_⟩
    have : ē = 0 := ((hφu _ hA).mul_right_eq_zero).1 h1
    rw [zero_sub, Ideal.neg_mem_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  by_cases hB : residue R (f.eval 0) ≠ 0
  · refine ⟨1, by simp, ?_⟩
    have : 1 - ē = 0 := ((hφu _ hB).mul_right_eq_zero).1 h0
    apply Ideal.Quotient.eq_zero_iff_mem.1
    rw [map_sub, map_one]
    exact this
  push Not at hA hB
  set F := f.map (residue R) with hFdef
  have hF0 : F ≠ 0 := (hfm.map _).ne_zero
  obtain ⟨h, hFh, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 1
  set b := F.rootMultiplicity 1
  have hF1 : F.eval 1 = 0 := by rw [hFdef, eval_one_map, hA]
  have hF00 : F.eval 0 = 0 := by rw [hFdef, eval_zero_map, hB]
  have hb : b ≠ 0 := by
    intro hb0
    apply hndvd
    rw [hb0, pow_zero, one_mul] at hFh
    rw [← hFh]
    exact dvd_iff_isRoot.2 hF1
  obtain ⟨u, v, huv⟩ : IsCoprime ((X - C 1) ^ b) h :=
    ((irreducible_X_sub_C (1 : ResidueField R)).coprime_iff_not_dvd.2 hndvd).pow_left
  have hq1 : (v * h).eval 1 = 1 := by
    have := congrArg (eval 1) huv
    rw [eval_add, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow hb, mul_zero,
      zero_add, eval_one] at this
    rw [eval_mul]
    exact this
  have hh0 : h.eval 0 = 0 := by
    have := congrArg (eval 0) hFh
    rw [hF00, eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have hq0 : (v * h).eval 0 = 0 := by rw [eval_mul, hh0, mul_zero]
  have hrel : (v * h) * (v * h) - v * h + (u * v) * F = 0 := by
    rw [hFh]
    linear_combination (v * h) * huv
  obtain ⟨q₀, hq₀⟩ := Polynomial.map_surjective (residue R) residue_surjective (v * h)
  obtain ⟨w₀, hw₀⟩ := Polynomial.map_surjective (residue R) residue_surjective (u * v)
  have hmapC : ∀ t : R[X], t.map (residue R) = 0 →
      AdjoinRoot.mk f t ∈ Ideal.map (algebraMap R (AdjoinRoot f)) (maximalIdeal R) := by
    intro t ht
    have ht' : t ∈ (maximalIdeal R).map C := by
      rw [Ideal.mem_map_C_iff]
      intro n
      rw [← residue_eq_zero_iff, ← coeff_map, ht, coeff_zero]
    have := Ideal.mem_map_of_mem (AdjoinRoot.mk f) ht'
    rw [Ideal.map_map] at this
    rw [AdjoinRoot.algebraMap_eq]
    exact this
  have hd : AdjoinRoot.mk f q₀ * AdjoinRoot.mk f q₀ - AdjoinRoot.mk f q₀ ∈
      Ideal.map (algebraMap R (AdjoinRoot f)) (maximalIdeal R) := by
    have := hmapC (q₀ * q₀ - q₀ + w₀ * f) (by
      rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hq₀, hw₀]
      exact hrel)
    rwa [map_add, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero] at this
  obtain ⟨e₀, he₀, he₀d⟩ := exists_idempotent_lift' (AdjoinRoot.powerBasis' hfm).basis (AdjoinRoot.mk f q₀) hd
  let ψ : AdjoinRoot f →ₐ[R] A := AdjoinRoot.liftAlgHom f (Algebra.ofId R A) c hf
  refine ⟨ψ e₀, by rw [← map_mul, he₀], ?_⟩
  have hψJ : ∀ x ∈ Ideal.map (algebraMap R (AdjoinRoot f)) (maximalIdeal R), ψ x ∈ I := by
    intro x hx
    have := Ideal.mem_map_of_mem (ψ : AdjoinRoot f →+* A) hx
    rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this
  have hφ0 : φ (q₀.eval 0) = 0 := hφ _ (by
    rw [← residue_eq_zero_iff, ← eval_zero_map, hq₀, hq0])
  have hφ1 : φ (q₀.eval 1) = 1 := by
    rw [← sub_eq_zero, ← map_one φ, ← map_sub]
    exact hφ _ (by rw [← residue_eq_zero_iff, map_sub, map_one, ← eval_one_map, hq₀, hq1, sub_self])
  have key : ψ (AdjoinRoot.mk f q₀) - c ∈ I := by
    change q₀.eval₂ (algebraMap R A) c - c ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.1
    rw [map_sub, Polynomial.hom_eval₂]
    change q₀.eval₂ φ ē - ē = 0
    rw [eval₂_idempotent φ he, hφ0, hφ1]
    ring
  have := Ideal.add_mem _ (hψJ _ he₀d) key
  rwa [map_sub, sub_add_sub_cancel] at this

end finite

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
