module

public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Degenerate simplices are determined by their faces

Two degenerate `(n + 1)`-simplices of a simplicial set with the same faces are equal
(`SSet.eq_of_degenerate_of_δ_eq`). This is the combinatorial input for choosing degenerate
simplices as the representatives of their fibrewise homotopy classes in the construction of minimal
subfibrations.
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet

variable {X : SSet.{u}} {n : ℕ}

lemma eq_σ_δ_of_mem_range {x : X _⦋n + 1⦌} (j : Fin (n + 1)) (hx : x ∈ Set.range (X.σ j)) :
    x = X.σ j (X.δ j.castSucc x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [δ_comp_σ_self_apply]

lemma mem_range_σ_of_lt {m : ℕ} {x y : X _⦋m + 2⦌} {i j : Fin (m + 2)} (hij : i < j)
    (hx : x ∈ Set.range (X.σ i)) (hy : y ∈ Set.range (X.σ j))
    (h : X.δ i.castSucc x = X.δ i.castSucc y) : x ∈ Set.range (X.σ j) := by
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
  have hle : i' ≤ j' := Fin.castSucc_lt_succ_iff.1 hij
  refine ⟨X.σ i' (X.δ i'.castSucc (X.δ j'.succ.castSucc y)), ?_⟩
  rw [← σ_comp_σ_apply hle, ← δ_comp_σ_of_le_apply (Fin.le_castSucc_iff.2 hij),
    ← eq_σ_δ_of_mem_range _ hy, ← h, ← eq_σ_δ_of_mem_range _ hx]

/-- **Degenerate simplices are determined by their faces.** -/
theorem eq_of_degenerate_of_δ_eq {x y : X _⦋n + 1⦌} (hx : x ∈ X.degenerate (n + 1))
    (hy : y ∈ X.degenerate (n + 1)) (h : ∀ k, X.δ k x = X.δ k y) : x = y := by
  rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have key : ∀ (k : Fin (n + 1)) (x y : X _⦋n + 1⦌), x ∈ Set.range (X.σ k) →
      (∀ k, X.δ k x = X.δ k y) → y ∈ Set.range (X.σ k) → x = y := by
    intro k x y hx h hy
    rw [eq_σ_δ_of_mem_range k hx, eq_σ_δ_of_mem_range k hy, h]
  rcases lt_trichotomy i j with hij | rfl | hij
  · cases n with
    | zero => exact absurd hij (by omega)
    | succ m => exact key j x y (mem_range_σ_of_lt hij hi hj (h _)) h hj
  · exact key i x y hi h hj
  · cases n with
    | zero => exact absurd hij (by omega)
    | succ m =>
      exact (key i y x (mem_range_σ_of_lt hij hj hi (h _).symm) (fun k => (h k).symm) hi).symm

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
