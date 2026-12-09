module

public import StableAdams.RingTheory.Henselian.Join.TensorProduct.FiniteFamily
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import StableAdams.RingTheory.Etale.IndEtale.NormalImage
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connected ind-étale algebras over a normal domain are domains

* `stage_eq_zero_or_eq_zero`: let `E` be étale over a normal domain `R` and `θ : E → B` an
  `R`-algebra map to a nontrivial, `R`-torsion-free ring `B` without nontrivial idempotents.
  If `θ (x * y) = 0` then `θ x = 0` or `θ y = 0`.  (The primitive idempotents of
  `Frac R ⊗ E = ∏ fields` come from `E` by normality; exactly one of them maps to `1`, and on its
  component `θ` is injective because `B` is torsion-free.)
* **`isDomain_of_isIndEtale`**: such a `B` which is ind-étale over `R` (finite-subset image form)
  is a domain.
-/

namespace StableAdams.HenselianJoin

open Polynomial
open scoped TensorProduct

universe u

section Stage

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {E : Type u} [CommRing E] [Algebra R E] [Algebra.Etale R E]
  {B : Type u} [CommRing B] [Algebra R B] [Nontrivial B]

omit [IsDomain R] [IsIntegrallyClosed R] in
/-- `E → Frac R ⊗ E` is injective for flat `E`. -/
theorem includeRight_injective_fraction :
    Function.Injective (Algebra.TensorProduct.includeRight :
      E →ₐ[R] FractionRing R ⊗[R] E) := by
  have h1 : Function.Injective ((Algebra.linearMap R (FractionRing R)).rTensor E) :=
    Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective R (FractionRing R))
  intro x y hxy
  apply (TensorProduct.lid R E).symm.injective
  apply h1
  simpa using hxy

/-- Elements of `Frac R ⊗ E` have denominators in `R`. -/
theorem exists_smul_eq_tmul (w : FractionRing R ⊗[R] E) :
    ∃ r : R, r ≠ 0 ∧ ∃ s : E, r • w = (1 : FractionRing R) ⊗ₜ s := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul k e =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) k
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • e, ?_⟩
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, hab,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨r₁, hr₁, s₁, hs₁⟩ := h₁
    obtain ⟨r₂, hr₂, s₂, hs₂⟩ := h₂
    refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, r₂ • s₁ + r₁ • s₂, ?_⟩
    rw [smul_add, mul_comm r₁ r₂, mul_smul, hs₁, mul_comm, mul_smul, hs₂, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul]

variable (hidem : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
  (htf : ∀ r : R, r ≠ 0 → ∀ b : B, algebraMap R B r * b = 0 → b = 0)

include hidem htf in
/-- **Stage splitting.** -/
theorem stage_eq_zero_or_eq_zero (θ : E →ₐ[R] B) (x y : E) (hxy : θ (x * y) = 0) :
    θ x = 0 ∨ θ y = 0 := by
  classical
  set K := FractionRing R
  obtain ⟨hart, hred⟩ := isArtinianRing_tensor (A := R) K (S := E)
  set S := K ⊗[R] E
  let ι₁ : E →ₐ[R] S := Algebra.TensorProduct.includeRight
  have hι₁ : Function.Injective ι₁ := includeRight_injective_fraction
  let ε := IsArtinianRing.equivPi S
  have : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  let fm : MaximalSpectrum S → S := fun m => ε.symm (Pi.single m 1)
  have hfm_idem : ∀ m, IsIdempotentElem (fm m) := fun m => by
    rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, mul_one]
  -- the idempotents come from `E`
  have hroot : ∀ m, ∃ e : E, fm m = (1 : K) ⊗ₜ e := fun m => by
    have hP : ((X * (X - C 1) : E[X])).Monic := monic_X.mul (monic_X_sub_C 1)
    refine exists_eq_tmul_one_of_root K (fm m) (X * (X - C 1)) hP ?_
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      eval_mul, eval_sub, eval_X, eval_C, map_one, Polynomial.map_one, eval_one]
    rw [mul_sub, mul_one, (hfm_idem m).eq, sub_self]
  choose e he using hroot
  have hιe : ∀ m, ι₁ (e m) = fm m := fun m => (he m).symm
  have he_idem : ∀ m, IsIdempotentElem (e m) := fun m => hι₁ (by
    rw [map_mul, hιe, (hfm_idem m).eq])
  have hsum : ∑ m, e m = 1 := hι₁ (by
    rw [map_sum, map_one]
    simp only [hιe, fm]
    rw [← map_sum, Finset.univ_sum_single, ← map_one ε.symm]; rfl)
  obtain ⟨m, hm⟩ : ∃ m, θ (e m) = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ m, θ (e m) = 0 := fun m =>
      ((hidem _ ((he_idem m).map θ)).resolve_right (hno m))
    have : θ 1 = 0 := by rw [← hsum, map_sum]; simp [h0]
    exact one_ne_zero (by rwa [map_one] at this)
  -- components at `m`
  have hcomp : ∀ z : E, ι₁ (e m * z) = 0 ↔ ε (ι₁ z) m = 0 := fun z => by
    rw [map_mul, hιe]
    constructor
    · intro h
      have := congrFun (congrArg ε h) m
      rwa [map_mul, ε.apply_symm_apply, map_zero, Pi.mul_apply, Pi.single_eq_same, one_mul,
        Pi.zero_apply] at this
    · intro h
      apply ε.injective
      funext n
      rw [map_mul, ε.apply_symm_apply, map_zero, Pi.mul_apply, Pi.zero_apply]
      by_cases hn : n = m
      · subst hn; rw [h, mul_zero]
      · rw [Pi.single_eq_of_ne hn, zero_mul]
  have hθe : ∀ z : E, θ z = θ (e m * z) := fun z => by rw [map_mul, hm, one_mul]
  -- `θ` is injective on the component
  have hinj : ∀ z : E, θ z = 0 → ε (ι₁ z) m = 0 := fun z hz => by
    by_contra hc
    letI := Ideal.Quotient.field m.asIdeal
    obtain ⟨w', hw'⟩ : ∃ w', ε (ι₁ z) m * w' = 1 := ⟨_, mul_inv_cancel₀ hc⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w'
    obtain ⟨r, hr, s, hs⟩ := exists_smul_eq_tmul (R := R) (E := E) w
    -- `e z s = r e`
    have hw2 : Ideal.Quotient.mk m.asIdeal (ι₁ z) * Ideal.Quotient.mk m.asIdeal w = 1 := by
      simpa [ε, IsArtinianRing.equivPi_apply] using hw'
    have h1 : ι₁ s = algebraMap R S r * w := by rw [← Algebra.smul_def, hs]; rfl
    have hkey : ι₁ (e m * (z * s - algebraMap R E r)) = 0 := by
      rw [hcomp]
      simp only [ε, IsArtinianRing.equivPi_apply, map_sub, map_mul, AlgHom.commutes, h1]
      linear_combination (Ideal.Quotient.mk m.asIdeal (algebraMap R S r)) * hw2
    have := congrArg θ (hι₁ (hkey.trans (map_zero ι₁).symm))
    rw [← hθe, map_zero, map_sub, map_mul, hz, zero_mul, zero_sub, AlgHom.commutes,
      neg_eq_zero] at this
    exact one_ne_zero (htf r hr 1 (by rw [mul_one]; exact this))
  have h := hinj _ hxy
  rw [map_mul, map_mul] at h
  rcases mul_eq_zero.1 (show ε (ι₁ x) m * ε (ι₁ y) m = 0 by
      letI := Ideal.Quotient.field m.asIdeal
      simpa using h) with hx | hy
  · left; rw [hθe, hι₁ (((hcomp x).2 hx).trans (map_zero ι₁).symm), map_zero]
  · right; rw [hθe, hι₁ (((hcomp y).2 hy).trans (map_zero ι₁).symm), map_zero]

end Stage

/-- **Connected, torsion-free ind-étale algebras over a normal domain are domains.** -/
theorem isDomain_of_isIndEtale {R B : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [Algebra R B] [Nontrivial B] (hB : IsIndEtale R B)
    (hidem : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1)
    (htf : ∀ r : R, r ≠ 0 → ∀ b : B, algebraMap R B r * b = 0 → b = 0) : IsDomain B := by
  classical
  haveI : NoZeroDivisors B := ⟨fun {x y} hxy => by
    obtain ⟨E, _, _, _, θ, hθ⟩ := hB {x, y}
    obtain ⟨x', hx'⟩ := hθ (show x ∈ (({x, y} : Finset B) : Set B) by simp)
    obtain ⟨y', hy'⟩ := hθ (show y ∈ (({x, y} : Finset B) : Set B) by simp)
    change θ x' = x at hx'
    change θ y' = y at hy'
    subst hx' hy'
    exact stage_eq_zero_or_eq_zero hidem htf θ x' y' (by rw [map_mul]; exact hxy)⟩
  exact NoZeroDivisors.to_isDomain B

end StableAdams.HenselianJoin
