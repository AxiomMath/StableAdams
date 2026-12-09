module

public import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalChains
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Alternating double sums

* **`alt_double_sum`**: for `g : Fin (n + 2) → Fin (n + 3) → A` with
  `g i j = g (j.castLT _) i.succ` for `j ≤ i`, the double alternating sum
  `∑ (-1)^(i + j) • g i j` vanishes. This is the combinatorial core of `d ∘ d = 0`, with the same
  bijection as Mathlib's `AlternatingFaceMapComplex.d_squared`.
* **`dD_dD`**: the diagonal differential squares to zero.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

/-- **The alternating double sum vanishes.** -/
theorem alt_double_sum {A : Type*} [AddCommGroup A] (n : ℕ) (g : Fin (n + 2) → Fin (n + 3) → A)
    (hg : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : (j : ℕ) ≤ i),
      g i j = g (Fin.castLT j (lt_of_le_of_lt hij i.is_lt)) i.succ) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), ((-1 : ℤ) ^ ((i : ℕ) + j)) • g i j = 0 := by
  rw [← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hij' : (j : ℕ) ≤ i := (Finset.mem_filter.mp hij).2
    dsimp only [φ]
    rw [hg i j hij', ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, mul_one, neg_neg]
    exact mul_comm _ _

variable {S : Bis}

/-- **The diagonal differential squares to zero.** -/
theorem dD_dD (n : ℕ) (c : CD S (n + 2)) : dD S n (dD S (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', add_zero]
  | single s z =>
    rw [dD_single, map_sum]
    simp only [map_zsmul, dD_single, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have := alt_double_sum n (fun i j => single (dface (S := S) i (dface j s)) z) (fun i j hij => by
      simp only [dface]
      rw [← act_comp, ← act_comp]
      have H : j ≤ Fin.castSucc i := by simpa [Fin.le_def] using hij
      rw [← δ_comp_δ'' H])
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add, add_comm]

end Diag

end StableAdams.EtaleHomotopyType
