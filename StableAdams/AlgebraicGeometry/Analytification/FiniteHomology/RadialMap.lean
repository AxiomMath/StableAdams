module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set

namespace StableAdams.AnalyticFiniteHomology

def radialDen {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (1 + ∑ i, x i ^ 2)

lemma radialDen_pos {n : ℕ} (x : Fin n → ℝ) : 0 < radialDen x := by
  apply Real.sqrt_pos.2
  positivity

lemma radialDen_sq {n : ℕ} (x : Fin n → ℝ) :
    radialDen x ^ 2 = 1 + ∑ i, x i ^ 2 := by
  apply Real.sq_sqrt
  positivity

def radialMap {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (1 / radialDen x) (fun i ↦ x i / radialDen x)

def upperHemisphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {z | 0 < z 0 ∧ ∑ i, z i ^ 2 = 1}

lemma radialMap_mem {n : ℕ} (x : Fin n → ℝ) : radialMap x ∈ upperHemisphere n := by
  refine ⟨by simpa [radialMap] using one_div_pos.2 (radialDen_pos x), ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [radialMap, Fin.cons_zero, Fin.cons_succ, div_pow, one_pow]
  rw [← Finset.sum_div, ← add_div, ← radialDen_sq x]
  exact div_self (pow_ne_zero _ (radialDen_pos x).ne')

def radialInverse {n : ℕ} (z : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ z i.succ / z 0

lemma radialInverse_radialMap {n : ℕ} (x : Fin n → ℝ) :
    radialInverse (radialMap x) = x := by
  funext i
  simp only [radialInverse, radialMap, Fin.cons_succ, Fin.cons_zero]
  field_simp [(radialDen_pos x).ne']

lemma radialDen_inverse {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ upperHemisphere n) : radialDen (radialInverse z) = 1 / z 0 := by
  have hs := hz.2
  rw [Fin.sum_univ_succ] at hs
  have hsq := radialDen_sq (radialInverse z)
  simp only [radialInverse, div_pow, ← Finset.sum_div] at hsq
  have hprod : (radialDen (radialInverse z) * z 0) ^ 2 = 1 := by
    rw [mul_pow, hsq]
    field_simp [hz.1.ne'] at *
    nlinarith
  have hpos : 0 < radialDen (radialInverse z) * z 0 :=
    mul_pos (radialDen_pos _) hz.1
  have heq : radialDen (radialInverse z) * z 0 = 1 := by nlinarith
  exact (eq_div_iff hz.1.ne').2 heq

lemma radialMap_radialInverse {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ upperHemisphere n) : radialMap (radialInverse z) = z := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [radialMap, Fin.cons_zero, radialDen_inverse hz, one_div_one_div]
  · simp only [radialMap, Fin.cons_succ, radialDen_inverse hz, radialInverse]
    field_simp [hz.1.ne']

lemma continuous_radialDen (n : ℕ) : Continuous (radialDen (n := n)) := by
  unfold radialDen
  fun_prop

lemma continuous_radialMap (n : ℕ) : Continuous (radialMap (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact continuous_const.div (continuous_radialDen n) (fun x ↦ (radialDen_pos x).ne')
  · exact (continuous_apply j).div (continuous_radialDen n) (fun x ↦ (radialDen_pos x).ne')

end StableAdams.AnalyticFiniteHomology
