module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.GraphDeformation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init

@[expose] public section

/-!
# Coordinates of a homotopy of cubes

A homotopy of `(k+1)`-cubes is read as a `(k+2)`-cube `y ↦ H (y 0, tail y)`: the homotopy
parameter is the first coordinate, the distinguished coordinate stays last. Elementary lemmas
relating `Fin.cons`, `Fin.tail`, `Fin.init`, `reflLast` and the cube boundary.
-/

open scoped unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {k : ℕ}

lemma reflLast_zero (x : Fin (k + 2) → I) : reflLast x 0 = x 0 := by
  have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
  rw [this, reflLast, Fin.snoc_castSucc]
  rfl

lemma tail_last (x : Fin (k + 2) → I) : Fin.tail x (Fin.last k) = x (Fin.last (k + 1)) := by
  simp [Fin.tail]

lemma tail_reflLast (x : Fin (k + 2) → I) : Fin.tail (reflLast x) = reflLast (Fin.tail x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [reflLast_last, tail_last, tail_last, reflLast_last]
  · change reflLast x (j.castSucc.succ) = reflLast (Fin.tail x) j.castSucc
    rw [reflLast, reflLast, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    simp only [Fin.init, Fin.tail, Fin.succ_castSucc]

lemma cons_last' (s : I) (y : Fin (k + 1) → I) :
    (Fin.cons s y : Fin (k + 2) → I) (Fin.last (k + 1)) = y (Fin.last k) := by
  rw [← Fin.succ_last, Fin.cons_succ]

lemma init_cons_apply_succ (s : I) (y : Fin (k + 1) → I) (j : Fin k) :
    Fin.init (Fin.cons s y : Fin (k + 2) → I) j.succ = Fin.init y j := by
  simp only [Fin.init]
  rw [← Fin.succ_castSucc, Fin.cons_succ]

lemma init_cons_mem_boundary_of (s : I) {y : Fin (k + 1) → I}
    (hy : Fin.init y ∈ Cube.boundary (Fin k)) :
    Fin.init (Fin.cons s y : Fin (k + 2) → I) ∈ Cube.boundary (Fin (k + 1)) := by
  obtain ⟨j, hj⟩ := hy
  exact ⟨j.succ, by rw [init_cons_apply_succ]; exact hj⟩

lemma init_cons_mem_boundary_of_end {s : I} (hs : s = 0 ∨ s = 1) (y : Fin (k + 1) → I) :
    Fin.init (Fin.cons s y : Fin (k + 2) → I) ∈ Cube.boundary (Fin (k + 1)) := by
  refine ⟨0, ?_⟩
  simp only [Fin.init]
  rw [show ((0 : Fin (k + 1)).castSucc : Fin (k + 2)) = 0 from rfl, Fin.cons_zero]
  exact hs

lemma init_tail_mem_boundary_cases {x : Fin (k + 2) → I}
    (hx : Fin.init x ∈ Cube.boundary (Fin (k + 1))) :
    (x 0 = 0 ∨ x 0 = 1) ∨ Fin.init (Fin.tail x) ∈ Cube.boundary (Fin k) := by
  obtain ⟨i, hi⟩ := hx
  revert hi
  refine Fin.cases (fun hi => Or.inl ?_) (fun j hj => Or.inr ⟨j, ?_⟩) i
  · simpa [Fin.init] using hi
  · simp only [Fin.init, Fin.tail] at hj ⊢
    rwa [← Fin.succ_castSucc] at hj

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision
