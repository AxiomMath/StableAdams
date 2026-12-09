module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Nagata's coordinate change for quasi-monic coordinates

The section `equivT` below is adapted from the
Mathlib file `Mathlib/RingTheory/NoetherNormalization.lean` (revision
16edf57de7933555826307a3d81b4391a3657a09; Copyright (c) 2025 Sihan Su; Apache 2.0; authors Riccardo
Brasca, Sihan Su, Wan Lin, Xiaoyang Su), where these declarations are private.
`T f` maps `X_i` to `X_i + X_0 ^ r_i` (`i ≠ 0`) and makes the leading coefficient of `f` in `X_0`
a unit (`T_leadingcoeff_isUnit`).

Added here: the polynomial homeomorphism `tau f` of `ℝⁿ⁺¹` with `eval x (T f P) = eval (tau f x) P`
(`eval_T`), and quasi-monicity of every member of a finite family after one change
(`isUnit_leadingCoeff_family`).
-/

noncomputable section

open Polynomial MvPolynomial Ideal Nat RingHom List

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal.Nagata

variable {k : Type*} [Field k] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) k)
variable (v w : Fin (n + 1) →₀ ℕ)

section equivT

/-- `up` is defined as `2 + f.totalDegree`. Any big enough number would work. -/
local notation3 "up" => 2 + f.totalDegree

variable {f v} in
lemma lt_up (vlt : ∀ i, v i < up) : ∀ l ∈ ofFn v, l < up := by
  grind

/-- `r` maps `(i : Fin (n + 1))` to `up ^ i`. -/
local notation3 "r" => fun (i : Fin (n + 1)) ↦ up ^ i.1

/-- We construct an algebra map `T1 f c` which maps `X_i` into `X_i + c • X_0 ^ r_i` when `i ≠ 0`
and `X_0` to `X_0`. -/
noncomputable abbrev T1 (c : k) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  aeval fun i ↦ if i = 0 then X 0 else X i + c • X 0 ^ r i

lemma t1_comp_t1_neg (c : k) : (T1 f c).comp (T1 f (-c)) = AlgHom.id _ _ := by
  rw [comp_aeval, ← MvPolynomial.aeval_X_left]
  ext i v
  cases i using Fin.cases <;> simp

/-- `T1 f 1` leads to an algebra equiv `T f`. -/
noncomputable abbrev T := AlgEquiv.ofAlgHom (T1 f 1) (T1 f (-1))
  (t1_comp_t1_neg f 1) (by simpa using t1_comp_t1_neg f (-1))

lemma sum_r_mul_ne (vlt : ∀ i, v i < up) (wlt : ∀ i, w i < up) (ne : v ≠ w) :
    ∑ x : Fin (n + 1), r x * v x ≠ ∑ x : Fin (n + 1), r x * w x := by
  intro h
  refine ne <| Finsupp.ext <| congrFun <| ofFn_inj.mp ?_
  apply ofDigits_inj_of_len_eq (Nat.lt_add_right f.totalDegree one_lt_two)
    (by simp) (lt_up vlt) (lt_up wlt)
  simpa only [ofDigits_eq_sum_mapIdx, mapIdx_eq_ofFn, get_ofFn, length_ofFn,
    Fin.val_cast, mul_comm, sum_ofFn] using! h

lemma degreeOf_zero_t {a : k} (ha : a ≠ 0) : ((T f) (monomial v a)).degreeOf 0 =
    ∑ i : Fin (n + 1), (r i) * v i := by
  rw [← natDegree_finSuccEquiv, monomial_eq, Finsupp.prod_pow v fun a ↦ X a]
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, map_mul, map_prod, map_pow,
    AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ite_eq_left,
    Fin.succ_ne_zero, ite_false, one_smul, map_add, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
    algebraMap_eq]
  have h (i : Fin n) :
      (Polynomial.C (X (R := k) i) + Polynomial.X ^ r i.succ) ^ v i.succ ≠ 0 :=
    pow_ne_zero (v i.succ) (leadingCoeff_ne_zero.mp <| by simp [add_comm, leadingCoeff_X_pow_add_C])
  rw [natDegree_mul (by simp [ha]) (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr
    (fun i _ ↦ h i))), natDegree_mul (by simp) (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ h i)),
    natDegree_prod _ _ (fun i _ ↦ h i), natDegree_finSuccEquiv, degreeOf_C]
  simpa only [natDegree_pow, zero_add, natDegree_X, mul_one, Fin.val_zero, pow_zero, one_mul,
    add_right_inj] using Finset.sum_congr rfl (fun i _ ↦ by
    rw [add_comm (Polynomial.C _), natDegree_X_pow_add_C, mul_comm])

/-- `T` maps different monomials of `f` to polynomials with different degrees in `X_0`. -/
lemma degreeOf_t_ne_of_ne (hv : v ∈ f.support) (hw : w ∈ f.support) (ne : v ≠ w) :
    (T f <| monomial v <| f.coeff v).degreeOf 0 ≠
    (T f <| monomial w <| f.coeff w).degreeOf 0 := by
  rw [degreeOf_zero_t _ _ <| mem_support_iff.mp hv, degreeOf_zero_t _ _ <| mem_support_iff.mp hw]
  refine sum_r_mul_ne f v w (fun i ↦ ?_) (fun i ↦ ?_) ne <;>
  exact lt_of_le_of_lt ((monomial_le_degreeOf i ‹_›).trans (degreeOf_le_totalDegree f i))
    (by lia)

lemma leadingCoeff_finSuccEquiv_t :
    (finSuccEquiv k n ((T f) ((monomial v) (f.coeff v)))).leadingCoeff =
    algebraMap k _ (f.coeff v) := by
  rw [monomial_eq, Finsupp.prod_fintype]
  · simp only [map_mul, map_prod, leadingCoeff_mul, leadingCoeff_prod]
    rw [AlgEquiv.ofAlgHom_apply, algHom_C, algebraMap_eq, finSuccEquiv_apply,
      eval₂Hom_C, coe_comp]
    simp only [AlgEquiv.ofAlgHom_apply, Function.comp_apply, leadingCoeff_C, map_pow,
      leadingCoeff_pow, algebraMap_eq]
    have : ∀ j, ((finSuccEquiv k n) ((T1 f) 1 (X j))).leadingCoeff = 1 := fun j ↦ by
      by_cases h : j = 0
      · simp [h, finSuccEquiv_apply]
      · simp only [aeval_eq_bind₁, bind₁_X_right, ite_eq_right h, one_smul, map_add, map_pow]
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h
        simp [finSuccEquiv_X_succ, finSuccEquiv_X_zero, add_comm]
    simp only [this, one_pow, Finset.prod_const_one, mul_one]
  exact fun i ↦ pow_zero _

/-- `T` maps `f` into some polynomial in `X_0` such that the leading coefficient is invertible. -/
lemma T_leadingcoeff_isUnit (fne : f ≠ 0) :
    IsUnit (finSuccEquiv k n (T f f)).leadingCoeff := by
  obtain ⟨v, vin, vs⟩ := Finset.exists_max_image f.support
    (fun v ↦ (T f ((monomial v) (f.coeff v))).degreeOf 0) (support_nonempty.mpr fne)
  set h := fun w ↦ (MvPolynomial.monomial w) (f.coeff w)
  simp only [← natDegree_finSuccEquiv] at vs
  replace vs : ∀ x ∈ f.support \ {v}, (finSuccEquiv k n ((T f) (h x))).degree <
      (finSuccEquiv k n ((T f) (h v))).degree := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
    apply degree_lt_degree <| lt_of_le_of_ne (vs x h1) ?_
    simpa only [natDegree_finSuccEquiv]
      using degreeOf_t_ne_of_ne f _ _ h1 vin <| ne_of_not_mem_cons h2
  have coeff : (finSuccEquiv k n ((T f) (h v + ∑ x ∈ f.support \ {v}, h x))).leadingCoeff =
      (finSuccEquiv k n ((T f) (h v))).leadingCoeff := by
    simp only [map_add, map_sum]
    rw [add_comm]
    apply leadingCoeff_add_of_degree_lt <| (lt_of_le_of_lt <| degree_sum_le _ _) ?_
    have h2 : h v ≠ 0 := by simpa [h] using mem_support_iff.mp vin
    replace h2 : (finSuccEquiv k n ((T f) (h v))) ≠ 0 := fun eq ↦ h2 <|
      by simpa only [map_eq_zero_iff _ (AlgEquiv.injective _)] using eq
    exact (Finset.sup_lt_iff <| Ne.bot_lt (fun x ↦ h2 <| degree_eq_bot.mp x)).mpr vs
  nth_rw 2 [← f.support_sum_monomial_coeff]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem vin h]
  rw [leadingCoeff_finSuccEquiv_t] at coeff
  simpa only [coeff, algebraMap_eq] using (mem_support_iff.mp vin).isUnit.map MvPolynomial.C

end equivT

section topology

variable (f : MvPolynomial (Fin (n + 1)) ℝ)

/-- The exponents `r_i = (2 + deg f) ^ i`. -/
abbrev rr (i : Fin (n + 1)) : ℕ := (2 + f.totalDegree) ^ i.1

/-- The point map of `T f`: `x_i ↦ x_i + x_0 ^ r_i` (`i ≠ 0`). -/
def tauFun (c : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then x 0 else x i + c * x 0 ^ rr f i

lemma continuous_tauFun (c : ℝ) : Continuous (tauFun f c) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = 0
  · simp only [tauFun, h, ite_true]; exact continuous_apply 0
  · simp only [tauFun, h, ite_false]; fun_prop

lemma tauFun_neg (c : ℝ) (x : Fin (n + 1) → ℝ) : tauFun f (-c) (tauFun f c x) = x := by
  funext i
  by_cases h : i = 0
  · subst h; simp [tauFun]
  · simp [tauFun, h]

/-- **The Nagata homeomorphism of `ℝⁿ⁺¹`.** -/
def tau : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) where
  toFun := tauFun f 1
  invFun := tauFun f (-1)
  left_inv x := tauFun_neg f 1 x
  right_inv x := by simpa using tauFun_neg f (-1) x
  continuous_toFun := continuous_tauFun f 1
  continuous_invFun := continuous_tauFun f (-1)

/-- `T f` is composition with `tau f`. -/
theorem eval_T (P : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) :
    eval x (T f P) = eval (tau f x) P := by
  simp only [AlgEquiv.ofAlgHom_apply]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    by_cases h : i = 0
    · simp [h, tau, tauFun]
    · simp [h, tau, tauFun]

/-- **Quasi-monic coordinates for a finite family.** After the Nagata change for the product,
every member has a unit leading coefficient in `X_0`. -/
theorem isUnit_leadingCoeff_family (F : Finset (MvPolynomial (Fin (n + 1)) ℝ)) (h0 : (0 : MvPolynomial (Fin (n + 1)) ℝ) ∉ F)
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P ∈ F) :
    IsUnit (finSuccEquiv ℝ n (T (F.prod id) P)).leadingCoeff := by
  classical
  set f := F.prod id with hfdef
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.2 fun Q hQ hQ0 => h0 (hQ0 ▸ hQ)
  have hu := T_leadingcoeff_isUnit f hf
  have hsplit : f = P * (F.erase P).prod id := (Finset.mul_prod_erase F id hP).symm
  have h2 : finSuccEquiv ℝ n (T f f) =
      finSuccEquiv ℝ n (T f P) * finSuccEquiv ℝ n (T f ((F.erase P).prod id)) := by
    rw [← map_mul, ← map_mul, ← hsplit]
  rw [h2, Polynomial.leadingCoeff_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

end topology

end StableAdams.ConnectiveComplexKTheory.SingularLocal.Nagata
