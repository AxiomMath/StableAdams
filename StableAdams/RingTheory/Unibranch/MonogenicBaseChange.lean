module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Flat base change of a monogenic presentation

Let `O` be a flat `A`-algebra, `B` an `A`-algebra and `T = O ⊗_A B`.

* `injective_smul_tensor`: if `a • _` is injective on `B`, it is injective on `T`.
* **`dvd_of_aeval_tmul_eq_zero`**: let `c ∈ B` and `μ ∈ A[X]` monic of degree `d` with `μ(c) = 0`.
  Suppose `1, c, …, c^{d-1}` are `A`-independent. Then every `q ∈ O[X]` with `q(1 ⊗ c) = 0` is
  divisible by `μ`. The remainder of `q` mod `μ` lies in `O ⊗ A^d`, and `O ⊗ A^d → O ⊗ B` is
  injective by flatness.
-/

noncomputable section

open Polynomial TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

variable {A B O : Type*} [CommRing A] [CommRing B] [CommRing O] [Algebra A B] [Algebra A O]
  [Module.Flat A O]

/-- **Scalar multiplication stays injective after flat base change.** -/
theorem injective_smul_tensor (a : A) (ha : Function.Injective fun b : B => a • b) :
    Function.Injective fun t : O ⊗[A] B => a • t := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := O)
    (LinearMap.lsmul A B a) ha
  have heq : ⇑((LinearMap.lsmul A B a).lTensor O) = fun t : O ⊗[A] B => a • t := by
    funext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul o b => simp [TensorProduct.tmul_smul]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  rwa [heq] at h

/-- **Divisibility by `μ` after flat base change.** -/
theorem dvd_of_aeval_tmul_eq_zero [Nontrivial O] {c : B} {μ : A[X]} (hμ : μ.Monic) (hμc : aeval c μ = 0)
    (hind : ∀ Q : A[X], Q.natDegree < μ.natDegree → aeval c Q = 0 → Q = 0)
    {q : O[X]} (hq : aeval ((1 : O) ⊗ₜ[A] c) q = 0) : μ.map (algebraMap A O) ∣ q := by
  classical
  set d := μ.natDegree with hddef
  set μO := μ.map (algebraMap A O)
  have hμO : μO.Monic := hμ.map _
  by_cases hd0 : d = 0
  · have : μ = 1 := eq_one_of_monic_natDegree_zero hμ hd0
    rw [show μO = 1 by simp [μO, this]]
    exact one_dvd q
  have hμO1 : μO ≠ 1 := fun h1 => by
    have : μO.natDegree = 0 := by rw [h1, natDegree_one]
    rw [hμ.natDegree_map] at this
    exact hd0 this
  set θ : O ⊗[A] B := (1 : O) ⊗ₜ[A] c
  have hθμ : aeval θ μO = 0 := by
    have : aeval θ μO = Algebra.TensorProduct.includeRight (R := A) (A := O) (aeval c μ) := by
      rw [aeval_map_algebraMap, ← aeval_algHom_apply]
      rfl
    rw [this, hμc, map_zero]
  -- the remainder
  set q' := q %ₘ μO
  have hq' : aeval θ q' = 0 := by
    have h := modByMonic_add_div q μO
    have : aeval θ q = aeval θ q' + aeval θ μO * aeval θ (q /ₘ μO) := by
      rw [← map_mul, ← map_add, h]
    rw [hθμ, zero_mul, add_zero] at this
    rw [← this, hq]
  have hdeg : q'.natDegree < d := by
    by_cases h0 : q' = 0
    · rw [h0, natDegree_zero]; omega
    · have := natDegree_modByMonic_lt q hμO hμO1
      rwa [hμ.natDegree_map] at this
  -- the coordinate map `A^d → B`
  let ψ : (Fin d → A) →ₗ[A] B := Fintype.linearCombination A (fun i : Fin d => c ^ (i : ℕ))
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    set Q : A[X] := ∑ i : Fin d, C (w i) * X ^ (i : ℕ)
    have hQd : Q.natDegree < d :=
      lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d - 1) fun i _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (by omega)) (by omega)
    have hQ0 : aeval c Q = 0 := by
      rw [← hw]
      simp [Q, ψ, Fintype.linearCombination_apply, map_sum, Algebra.smul_def]
    have hQ := hind Q hQd hQ0
    funext i
    have := congrArg (fun P : A[X] => P.coeff i) hQ
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right (fun h => hji (Fin.ext h).symm))
      (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl] at this
    exact this
  have hψO := Module.Flat.lTensor_preserves_injective_linearMap (M := O) ψ hψ
  set v : Fin d → O := fun i => q'.coeff i
  set ξ := (TensorProduct.piScalarRight A O O (Fin d)).symm v
  have hξ : ξ = ∑ i : Fin d, v i ⊗ₜ[A] (Pi.single i (1 : A) : Fin d → A) := by
    have hv : v = ∑ i : Fin d, Pi.single i (v i) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    change (TensorProduct.piScalarRight A O O (Fin d)).symm v = _
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [TensorProduct.piScalarRight_symm_single]
  have himg : ψ.lTensor O ξ = aeval θ q' := by
    rw [hξ, map_sum, aeval_eq_sum_range' hdeg]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul]
    have : ψ (Pi.single i 1) = c ^ (i : ℕ) := by
      simp [ψ, Fintype.linearCombination_apply, Pi.single_apply]
    rw [this]
    simp only [θ, Algebra.TensorProduct.tmul_pow, one_pow, v]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hξ0 : ξ = 0 := hψO (by rw [himg, hq', map_zero])
  have hv0 : v = 0 := by
    have := congrArg (TensorProduct.piScalarRight A O O (Fin d)) hξ0
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  have hq'0 : q' = 0 := by
    ext j
    rw [coeff_zero]
    by_cases hj : j < d
    · exact congrFun hv0 ⟨j, hj⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact (modByMonic_eq_zero_iff_dvd hμO).1 hq'0

end AnalyticNormal

end StableAdams.EtaleHomotopyType
