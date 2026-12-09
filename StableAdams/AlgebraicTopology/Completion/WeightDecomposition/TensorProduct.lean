module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Weight decompositions and tensor products

A *weight decomposition* of an endomorphism `T` of an `R`-module (`R` a field of characteristic
zero) is a family of orthogonal idempotents `E w` (`w < n`) summing to `1` with
`T = Σ_{w < n} 2^w • E w`. If `T` and `h` have weight decompositions with no weight-`0` part,
then `T ⊗ h` has no eigenvector of eigenvalue `2` (`noTwo_tensor`, `NoTwo.eq_zero_of_eigen`): every
weight of `T ⊗ h` is at least `2`. Weight decompositions transport along linear equivalences
(`WeightDecomp.transport`).
-/

open Finset TensorProduct Polynomial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

variable {R : Type*} [Field R] [CharZero R]

/-- A weight decomposition of `T` with weights `< n` and no weight-`0` part. -/
structure WeightDecomp {V : Type*} [AddCommGroup V] [Module R V] (T : Module.End R V) where
  n : ℕ
  E : ℕ → Module.End R V
  sum_eq : ∑ w ∈ range n, E w = 1
  mul_eq : ∀ w v, w < n → v < n → E w * E v = if v = w then E w else 0
  zero_eq : E 0 = 0
  T_eq : T = ∑ w ∈ range n, ((2 : R) ^ w) • E w

namespace WeightDecomp

variable {V : Type*} [AddCommGroup V] [Module R V] {T : Module.End R V} (D : WeightDecomp T)

omit [CharZero R] in
lemma T_E (w : ℕ) (hw : w < D.n) : T * D.E w = ((2 : R) ^ w) • D.E w := by
  rw [congrArg (· * D.E w) D.T_eq, Finset.sum_mul]
  simp_rw [smul_mul_assoc]
  rw [Finset.sum_eq_single w]
  · rw [D.mul_eq w w hw hw, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · intro v hv hvw
    rw [D.mul_eq v w (mem_range.mp hv) hw, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hvw)), smul_zero]
  · intro h; exact absurd (mem_range.mpr hw) h

/-- Transport of a weight decomposition along a linear equivalence. -/
def transport {V' : Type*} [AddCommGroup V'] [Module R V'] (e : V ≃ₗ[R] V') {T' : Module.End R V'}
    (hT : T' = e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) : WeightDecomp T' where
  n := D.n
  E w := e.toLinearMap ∘ₗ D.E w ∘ₗ e.symm.toLinearMap
  sum_eq := by
    ext x
    have := LinearMap.congr_fun D.sum_eq (e.symm x)
    simp only [LinearMap.sum_apply, Module.End.one_apply] at this
    simp [LinearMap.sum_apply, ← map_sum, this]
  mul_eq w v hw hv := by
    change (e.toLinearMap ∘ₗ D.E w ∘ₗ e.symm.toLinearMap) ∘ₗ
      (e.toLinearMap ∘ₗ D.E v ∘ₗ e.symm.toLinearMap) = _
    have h := D.mul_eq w v hw hv
    split_ifs with hvw
    · subst hvw
      ext x
      have := LinearMap.congr_fun h (e.symm x)
      simp only [Module.End.mul_apply, ite_true] at this
      simp [this]
    · ext x
      have := LinearMap.congr_fun h (e.symm x)
      simp only [Module.End.mul_apply, ite_eq_right_of_eq_false _ _ (eq_false hvw), LinearMap.zero_apply] at this
      simp [this]
  zero_eq := by
    rw [D.zero_eq]
    ext x
    simp
  T_eq := by
    ext x
    have := LinearMap.congr_fun D.T_eq (e.symm x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply] at this
    rw [hT]
    simp [LinearMap.sum_apply, this, map_sum, map_smul]

end WeightDecomp

variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

omit [CharZero R] in
lemma map_sum_sum {n m : ℕ} (E : ℕ → Module.End R V) (F : ℕ → Module.End R W) :
    TensorProduct.map (∑ w ∈ range n, E w) (∑ v ∈ range m, F v) =
      ∑ w ∈ range n, ∑ v ∈ range m, TensorProduct.map (E w) (F v) := by
  rw [← TensorProduct.mapBilinear_apply, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  rfl

/-! ### Annihilating polynomials -/

section Poly

variable {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

omit [CharZero R] in
/-- `p(f) x = p(μ) x` for any `x` with `f x = μ x`. -/
lemma aeval_apply_of_eq_smul {f : Module.End R M} {μ : R} {x : M} (h : f x = μ • x) (p : R[X]) :
    aeval f p x = p.eval μ • x := by
  refine p.induction_on ?_ ?_ ?_
  · intro a; simp [Module.algebraMap_end_apply]
  · intro p q hp hq; simp [hp, hq, add_smul]
  · intro n a hna
    rw [mul_comm, pow_succ', mul_assoc, map_mul, Module.End.mul_apply, mul_comm, hna]
    simp only [h, map_smul, smul_smul, aeval_X, eval_mul, eval_C, eval_pow, eval_X]
    ring_nf

omit [CharZero R] in
lemma pow_intertwine {f : Module.End R M} {f' : Module.End R M'} (e : M →ₗ[R] M')
    (he : ∀ x, e (f x) = f' (e x)) (n : ℕ) (x : M) : e ((f ^ n) x) = (f' ^ n) (e x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he, ih]

omit [CharZero R] in
/-- Intertwining passes to polynomials. -/
lemma aeval_intertwine {f : Module.End R M} {f' : Module.End R M'} (e : M →ₗ[R] M')
    (he : ∀ x, e (f x) = f' (e x)) (p : R[X]) (x : M) : e (aeval f p x) = aeval f' p (e x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, pow_intertwine e he]

/-- `f` is annihilated by a polynomial not vanishing at `2`. -/
def NoTwo (f : Module.End R M) : Prop := ∃ p : R[X], p.eval 2 ≠ 0 ∧ aeval f p = 0

omit [CharZero R] in
lemma NoTwo.eq_zero_of_eigen {f : Module.End R M} (hf : NoTwo f) {x : M} (hx : f x = (2 : R) • x) :
    x = 0 := by
  obtain ⟨p, hp, hp0⟩ := hf
  have := aeval_apply_of_eq_smul hx p
  rw [hp0, LinearMap.zero_apply] at this
  exact (smul_eq_zero.mp this.symm).resolve_left hp

omit [CharZero R] in
lemma NoTwo.of_linearEquiv {f : Module.End R M} {f' : Module.End R M'} (e : M ≃ₗ[R] M')
    (he : ∀ x, e (f x) = f' (e x)) (hf' : NoTwo f') : NoTwo f := by
  obtain ⟨p, hp, hp0⟩ := hf'
  refine ⟨p, hp, LinearMap.ext fun x => e.injective ?_⟩
  rw [LinearMap.zero_apply, map_zero]
  have := aeval_intertwine e.toLinearMap he p x
  simp only [LinearEquiv.coe_coe] at this
  rw [this, hp0, LinearMap.zero_apply]

/-- **The weights of a tensor product of positive-weight decompositions are `≥ 2`.** -/
theorem noTwo_tensor {T : Module.End R V} {h : Module.End R W} (D : WeightDecomp T)
    (D' : WeightDecomp h) : NoTwo (TensorProduct.map T h) := by
  classical
  let S : Finset (ℕ × ℕ) := ((range D.n) ×ˢ (range D'.n)).filter fun q => q.1 ≠ 0 ∧ q.2 ≠ 0
  let Q : R[X] := ∏ q ∈ S, (X - C ((2 : R) ^ (q.1 + q.2)))
  refine ⟨Q, ?_, ?_⟩
  · rw [eval_prod, Finset.prod_ne_zero_iff]
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_product, mem_range] at hq
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro h2
    have h2' : ((2 ^ (q.1 + q.2) : ℕ) : R) = ((2 : ℕ) : R) := by push_cast; exact h2.symm
    have := Nat.cast_injective h2'
    have h4 : 2 ^ 2 ≤ 2 ^ (q.1 + q.2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.zero_apply]
    have hx1 : x = ∑ w ∈ range D.n, ∑ v ∈ range D'.n, TensorProduct.map (D.E w) (D'.E v) x := by
      have := congrArg (fun f => f x) (map_sum_sum (R := R) D.E D'.E (n := D.n) (m := D'.n))
      simp only [D.sum_eq, D'.sum_eq, LinearMap.sum_apply] at this
      rw [← this]
      change x = TensorProduct.map LinearMap.id LinearMap.id x
      rw [TensorProduct.map_id, LinearMap.id_apply]
    rw [hx1, map_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [mem_range] at hw hv
    have heig : TensorProduct.map T h (TensorProduct.map (D.E w) (D'.E v) x) =
        ((2 : R) ^ (w + v)) • TensorProduct.map (D.E w) (D'.E v) x := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      change TensorProduct.map (T * D.E w) (h * D'.E v) x = _
      rw [D.T_E w hw, D'.T_E v hv, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, pow_add]
    rw [aeval_apply_of_eq_smul heig]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · rw [D.zero_eq, TensorProduct.map_zero_left, LinearMap.zero_apply, smul_zero]
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · rw [D'.zero_eq, TensorProduct.map_zero_right, LinearMap.zero_apply, smul_zero]
    have hmem : (w, v) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, mem_range]
      omega
    rw [eval_prod, Finset.prod_eq_zero hmem (by rw [eval_sub, eval_X, eval_C, sub_self]),
      zero_smul]

end Poly

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
