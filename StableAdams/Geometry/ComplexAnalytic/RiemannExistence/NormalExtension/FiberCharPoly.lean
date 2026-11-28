module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.SymmetricFunction
public import StableAdams.AlgebraicGeometry.Analytification.HypersurfaceComplement
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.ModerateGrowth.HypersurfaceComplement
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre characteristic polynomial over `ℂ[z][1/Δ]`

Let `q : X → {Δ ≠ 0}` be a surjective finite covering of constant degree `d`. Let `σ` be
holomorphic on every sheet with moderate growth.

* `exists_coeff_A`: each `e_k(σ(fibre))` is a function `χ ↦ χ c` for some `c ∈ A = ℂ[z][1/Δ]`.
  It is holomorphic (`differentiableOn_esymmZ`) and moderate, so G1′ applies
  (`exists_poly_of_moderate2`).
* `charP d c = X^d + ∑_{i<d} (-1)^{d-i} c_{d-i} X^i ∈ A[X]` is monic, and `charP_map` identifies
  its image at a point with `∏_{y ∈ q⁻¹(z)} (X - σ y)`.
-/

noncomputable section

open Set Filter Topology Function Polynomial

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV StableAdams.AlgebraicPermutativeCategories

variable {n : ℕ} {Δ : MvPolynomial (Fin n) ℂ} {X : Type*} [TopologicalSpace X] [T2Space X]
  {q : X → UDelta Δ} (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)

/-- `ℂ[z][1/Δ]`. -/
abbrev ADelta (Δ : MvPolynomial (Fin n) ℂ) := Localization.Away Δ

include hq in
/-- **The symmetric functions lie in `ℂ[z][1/Δ]`.** -/
theorem exists_coeff_A (hΔ : Δ ≠ 0) (hsurj : Surjective q) {σ : X → ℂ} (hσ : HoloX hq σ)
    {C : ℝ} {a b : ℕ}
    (hmod : ∀ x : X, ‖MvPolynomial.eval (q x : Fin n → ℂ) Δ‖ ^ b * ‖σ x‖ ≤
      C * (1 + ‖(q x : Fin n → ℂ)‖) ^ a)
    {d : ℕ} (hd : ∀ w, (hfin w).toFinset.card = d) (k : ℕ) :
    ∃ c : ADelta Δ, ∀ χ : AffPt (ADelta Δ),
      χ c = esymmZ hfin σ k (deltaHomeo Δ χ : Fin n → ℂ) := by
  set C' : ℝ := (d.choose k : ℝ) * |C| ^ k
  have hb : ∀ z, MvPolynomial.eval z Δ ≠ 0 →
      ‖MvPolynomial.eval z Δ‖ ^ (b * k) * ‖esymmZ hfin σ k z‖ ≤ C' * (1 + ‖z‖) ^ (a * k) := by
    intro z hz
    set δ := ‖MvPolynomial.eval z Δ‖
    have hδ : 0 < δ := norm_pos_iff.2 hz
    set M : ℝ := |C| * (1 + ‖z‖) ^ a / δ ^ b
    have hM : ∀ x : X, (q x : Fin n → ℂ) = z → ‖σ x‖ ≤ M := by
      intro x hx
      have h1 := hmod x
      rw [hx] at h1
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h := norm_esymmZ_le hfin σ k (show z ∈ UDelta Δ from hz) hM
    rw [hd] at h
    calc δ ^ (b * k) * ‖esymmZ hfin σ k z‖ ≤ δ ^ (b * k) * ((d.choose k : ℝ) * M ^ k) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (d.choose k : ℝ) * (δ ^ b * M) ^ k := by rw [mul_pow, pow_mul]; ring
      _ = C' * (1 + ‖z‖) ^ (a * k) := by
          have : δ ^ b * M = |C| * (1 + ‖z‖) ^ a := by
            simp only [M]; field_simp
          rw [this, mul_pow, ← pow_mul]; simp only [C']; ring
  obtain ⟨P, hP⟩ := exists_poly_of_moderate2 hΔ
    (differentiableOn_esymmZ (isOpen_UDelta Δ) hq hfin hsurj hσ k) hb
  refine ⟨IsLocalization.mk' (ADelta Δ) P (⟨Δ ^ (b * k), b * k, rfl⟩ : Submonoid.powers Δ),
    fun χ => ?_⟩
  rw [apply_mk'_deltaHomeo]
  have hz : MvPolynomial.eval (deltaHomeo Δ χ : Fin n → ℂ) Δ ≠ 0 := (deltaHomeo Δ χ).2
  rw [← hP _ hz]
  field_simp

/-- The fibre characteristic polynomial with coefficients `c`. -/
def charP (d : ℕ) (c : ℕ → ADelta Δ) : (ADelta Δ)[X] :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C ((-1) ^ (d - i) * c (d - i)) * Polynomial.X ^ (i : ℕ)

lemma charP_monic (d : ℕ) (c : ℕ → ADelta Δ) : (charP d c).Monic :=
  Polynomial.monic_X_pow_add (degree_sum_fin_lt _)

/-- **The characteristic polynomial at a point.** -/
lemma charP_map {σ : X → ℂ} {d : ℕ} (hd : ∀ w, (hfin w).toFinset.card = d) {c : ℕ → ADelta Δ}
    (hc : ∀ k (χ : AffPt (ADelta Δ)), χ (c k) = esymmZ hfin σ k (deltaHomeo Δ χ : Fin n → ℂ))
    (χ : AffPt (ADelta Δ)) :
    (charP d c).map χ.toRingHom =
      (((hfin (deltaHomeo Δ χ)).toFinset.val.map σ).map fun t => Polynomial.X - Polynomial.C t).prod := by
  classical
  set w := deltaHomeo Δ χ
  set s : Multiset ℂ := (hfin w).toFinset.val.map σ
  have hs : Multiset.card s = d := by simp [s, hd w]
  have hcs : ∀ k, χ (c k) = s.esymm k := fun k => by
    rw [hc k χ, esymmZ_of_mem hfin σ k w.2]
  ext k
  simp only [charP, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases lt_trichotomy k d with hk | hk | hk
  · rw [Multiset.prod_X_sub_C_coeff s (by omega), hs, ite_eq_right (by omega)]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
    · simp only [ite_eq_left rfl, mul_one, zero_add, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_mul, map_pow, map_neg, map_one, hcs, ite_true]
    · intro i _ hik
      rw [ite_eq_right (fun h => hik (Fin.ext h.symm)), mul_zero]
    · simp
  · subst hk
    rw [Multiset.prod_X_sub_C_coeff s (by omega), hs, ite_eq_left rfl]
    have h0 : ∑ i : Fin k, ((χ : ADelta Δ →ₐ[ℂ] ℂ) : ADelta Δ →+* ℂ) ((-1) ^ (k - i) * c (k - i)) *
        (if k = (i : ℕ) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega), mul_zero]
    simp only [AlgHom.toRingHom_eq_coe] at h0 ⊢
    rw [h0, Nat.sub_self, pow_zero, Multiset.esymm, Multiset.powersetCard_zero_left]
    simp
  · rw [ite_eq_right (by omega)]
    have h0 : ∑ i : Fin d, ((χ : ADelta Δ →ₐ[ℂ] ℂ) : ADelta Δ →+* ℂ) ((-1) ^ (d - i) * c (d - i)) *
        (if k = (i : ℕ) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega), mul_zero]
    simp only [AlgHom.toRingHom_eq_coe] at h0 ⊢
    rw [h0, zero_add]
    symm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hs]
    exact hk

end RDom

end StableAdams.EtaleHomotopyType
