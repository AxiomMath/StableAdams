module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.MinRadiusNormalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The all-collapsed face of the GL-side block family

* **`blockF_zero_gen`**: on all block strings (tips, ends, interior), with root cluster everything, the all-collapsed
  face of the block family is `∞` if some block is at a tip, and otherwise `b ↦ μ⁻¹ • cvec (x b)` with
  `μ = min_b r_b` (common-minimum normalization of the cone vectors).
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

section gen

variable {n : ℕ} (d : Fin n → ℕ) (m : Fin n → ℕ) (C : (l : Fin n) → Fin (m l + 1) → Finset (Fin n))
  (hmem : ∀ l i, l ∈ C l i) (hroot : ∀ l, C l (Fin.last (m l)) = Finset.univ)

include hroot in
lemma blockE_zero_gen [NeZero n] (x : BStr d) (hx : ∀ j, (rad (x j) : ℝ) ≠ 0) (l : Fin n) :
    blockE d m C hmem (x, fun _ _ => 0) l = Finset.univ.inf' Finset.univ_nonempty fun j => (rad (x j) : ℝ) := by
  unfold blockE effDen
  have h : ∀ i : Fin (m l), blockD d m C hmem l x (fun _ _ => 0) i = blockR d m C hmem l x i.succ := by
    intro i; unfold blockD; simp
  simp only [h]
  rw [telescope _ (fun i => blockR_pos d m C hmem l hx i)]
  unfold blockR
  simp only [hroot l]

open Classical in
include hroot in
/-- **The all-collapsed face on all block strings: common-minimum normalization of the cone vectors.** -/
theorem blockF_zero_gen [NeZero n] (x : BStr d) :
    blockF d m C hmem (x, fun _ _ => 0) =
      if ∃ j, (rad (x j) : ℝ) = 0 then OnePoint.infty
      else ((fun b => ((((Finset.univ.inf' Finset.univ_nonempty fun j => (rad (x j) : ℝ)))⁻¹ : ℝ) : ℂ) • cvec (x b) :
        BVec d) : OnePoint (BVec d)) := by
  by_cases h : ∃ j, (rad (x j) : ℝ) = 0
  · simp only [h, ↓reduceIte]
    rw [blockF, genFD_of_zero d _ (q := (x, fun _ _ => 0)) h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rw [blockF, genFD_of_pos d _ (q := (x, fun _ _ => 0)) h]
    congr 1
    funext b
    rw [blockE_zero_gen d m C hmem hroot x h b]
    unfold cvec
    rw [smul_smul]
    congr 1
    push_cast
    ring

end gen

/-! ### Two blocks -/

variable {i j : ℕ}

lemma append_smul {p q : ℕ} (c : ℂ) (u : Fin p → ℂ) (v : Fin q → ℂ) :
    c • Fin.append u v = Fin.append (c • u) (c • v) := by
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp [Fin.append_left, Fin.append_right]

variable (m : Fin 2 → ℕ) (C : (l : Fin 2) → Fin (m l + 1) → Finset (Fin 2)) (hmem : ∀ l i, l ∈ C l i)
  (hroot : ∀ l, C l (Fin.last (m l)) = Finset.univ)

end StableAdams.ArithmeticFractureSquare.Coherent
