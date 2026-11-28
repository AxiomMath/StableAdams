module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open MvPolynomial

namespace StableAdams.AnalyticFiniteHomology

lemma exists_radialPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ∃ (d : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℝ),
      ∀ (t : ℝ), t ≠ 0 → ∀ y : Fin n → ℝ,
        eval (Fin.cons t y) Q = t ^ d * eval (fun i ↦ y i / t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by intros; simp⟩
  | add P Q hP hQ =>
    obtain ⟨d, P', hP⟩ := hP
    obtain ⟨e, Q', hQ⟩ := hQ
    refine ⟨d + e, X 0 ^ e * P' + X 0 ^ d * Q', ?_⟩
    intro t ht y
    simp only [map_add, map_mul, map_pow, eval_X, Fin.cons_zero, hP t ht y, hQ t ht y]
    rw [pow_add]
    ring
  | mul_X P i hP =>
    obtain ⟨d, P', hP⟩ := hP
    refine ⟨d + 1, P' * X i.succ, ?_⟩
    intro t ht y
    simp only [map_mul, eval_X, Fin.cons_succ, hP t ht y, pow_succ]
    field_simp

noncomputable def radialDegree {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : ℕ :=
  (exists_radialPolynomial P).choose

noncomputable def radialPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  (exists_radialPolynomial P).choose_spec.choose

lemma eval_radialPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (t : ℝ) (ht : t ≠ 0) (y : Fin n → ℝ) :
    eval (Fin.cons t y) (radialPolynomial P) =
      t ^ radialDegree P * eval (fun i ↦ y i / t) P :=
  (exists_radialPolynomial P).choose_spec.choose_spec t ht y

lemma eval_radialPolynomial_eq_zero_iff {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (z : Fin (n + 1) → ℝ) (ht : z 0 ≠ 0) :
    eval z (radialPolynomial P) = 0 ↔ eval (fun i ↦ z i.succ / z 0) P = 0 := by
  have h := eval_radialPolynomial P (z 0) ht (Fin.tail z)
  rw [Fin.cons_self_tail] at h
  rw [h, mul_eq_zero]
  simp [ht, Fin.tail]

end StableAdams.AnalyticFiniteHomology
