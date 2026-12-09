module

public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.CoordinateReindex
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The first exterior power, rank-zero classes, and exterior powers above the rank

* `ginf_zero_eq`, **`eq_zeroS_of_rank`**: `G∞(0)` is the single point `0`, so a classifying map of rank zero
  everywhere *is* the zero map (`grass_zero`);
* **`lamS_eq_zero`**: `λᵏ v = 0` when every rank of `v` is `< k` (in particular `λᵏ L = 0` for a line, `k ≥ 2`);
* `pow2Inj` (`a ↦ 2ᵃ`, the codes of the singletons), `extZ_one`: `λ¹` is the conjugation by `pow2Inj`;
* **`lamS_one`**: `λ¹ v = v` (`homotopic_of_conj`).
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

theorem ginf_zero_eq (z : Ginf 0) : z = zeroG := by
  obtain ⟨N, P, hP⟩ := z.2
  have h0 : P.1 = 0 := (grass_zero N P.1).1 P.2
  refine Subtype.ext ?_
  rw [← hP, zeroG_val]
  funext i j
  unfold padG
  split_ifs <;> simp [h0]

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

omit [CompactSpace X] in
/-- **A classifying map of rank zero everywhere is the zero map.** -/
theorem eq_zeroS_of_rank (f : C(X, MS)) (h : ∀ x, (f x).1 = 0) : f = zeroS := by
  refine ContinuousMap.ext fun x => ?_
  rcases hf : f x with ⟨n, P⟩
  have hn : n = 0 := by have := h x; rw [hf] at this; exact this
  subst hn
  change (⟨0, P⟩ : MS) = ⟨0, zeroG⟩
  rw [ginf_zero_eq P]

/-- **Exterior powers above the rank vanish.** -/
theorem lamS_eq_zero (k : ℕ) (v : VectS X) (h : ∀ x, rankS v x < k) : lamS k v = 0 := by
  induction v using Quotient.inductionOn with | h f => ?_
  change (⟦(lamMS k).comp f⟧ : VectS X) = ⟦zeroS⟧
  rw [eq_zeroS_of_rank ((lamMS k).comp f) fun x => Nat.choose_eq_zero_of_lt (h x)]

/-! ### The first exterior power -/

theorem fs_pow2 (a : ℕ) : fs (2 ^ a) = {a} := by
  have : Finset.equivBitIndices.symm {a} = 2 ^ a := by
    change ∑ i ∈ ({a} : Finset ℕ), 2 ^ i = 2 ^ a
    rw [Finset.sum_singleton]
  rw [← this]
  exact Finset.equivBitIndices.apply_symm_apply _

theorem eq_pow2_of_card {i : ℕ} (h : (fs i).card = 1) : ∃ m, fs i = {m} ∧ i = 2 ^ m := by
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h
  refine ⟨m, hm, ?_⟩
  have := Finset.equivBitIndices.symm_apply_apply i
  rw [← this]
  change Finset.equivBitIndices.symm (fs i) = 2 ^ m
  rw [hm]
  change ∑ x ∈ ({m} : Finset ℕ), 2 ^ x = 2 ^ m
  rw [Finset.sum_singleton]

/-- The codes of the singletons, `a ↦ 2ᵃ`. -/
def pow2Inj : CoordInj where
  σ a := 2 ^ a
  σinv i := Nat.log 2 i
  R i := decide ((fs i).card = 1)
  hR i := by
    constructor
    · intro h
      obtain ⟨m, -, rfl⟩ := eq_pow2_of_card (of_decide_eq_true h)
      exact ⟨m, rfl⟩
    · rintro ⟨a, rfl⟩
      simp [fs_pow2]
  hinv a := Nat.log_pow (by norm_num) a
  S N := 2 ^ N
  hS _ _ h := Nat.pow_lt_pow_right (by norm_num) h

theorem extZ_one (z : ℕ → ℕ → ℂ) (i j : ℕ) : extZ 1 z i j = pow2Inj.conjZ z i j := by
  unfold extZ CoordInj.conjZ
  by_cases hi : (fs i).card = 1 <;> by_cases hj : (fs j).card = 1
  · obtain ⟨m, hm, rfl⟩ := eq_pow2_of_card hi
    obtain ⟨m', hm', rfl⟩ := eq_pow2_of_card hj
    rw [dite_eq_left ⟨hi, hj⟩]
    simp only [pow2Inj, hi, hj, decide_true, and_self, ↓reduceIte, Nat.log_pow (by norm_num : 1 < 2)]
    rw [Matrix.det_unique]
    simp only [Matrix.of_apply]
    congr 1
    · have := Finset.orderEmbOfFin_singleton m (default : Fin 1)
      simpa [hm] using this
    · have := Finset.orderEmbOfFin_singleton m' (default : Fin 1)
      simpa [hm'] using this
  · rw [dite_eq_right (fun h => hj h.2)]; simp only [pow2Inj, decide_eq_true_eq]; rw [ite_eq_right (fun h => hj h.2)]
  · rw [dite_eq_right (fun h => hi h.1)]; simp only [pow2Inj, decide_eq_true_eq]; rw [ite_eq_right (fun h => hi h.1)]
  · rw [dite_eq_right (fun h => hi h.1)]; simp only [pow2Inj, decide_eq_true_eq]; rw [ite_eq_right (fun h => hi h.1)]

/-- **The first exterior power is the identity.** -/
theorem lamS_one (v : VectS X) : lamS 1 v = v := by
  induction v using Quotient.inductionOn with | h f => ?_
  refine (Quotient.sound (homotopic_of_conj pow2Inj f ((lamMS 1).comp f) (fun x => Nat.choose_one_right _)
    fun x => ?_)).symm
  funext i j
  change extZ 1 (f x).2.1 i j = _
  exact extZ_one _ i j

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
