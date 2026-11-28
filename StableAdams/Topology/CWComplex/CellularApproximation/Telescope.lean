module

public import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The vertex subcomplex of a CW complex

`vertexSubcomplex j`: a `0`-cell `{v}` of a CW complex structured on its whole space is a
subcomplex, with underlying set `{v}` (`coe_vertexSubcomplex`).
-/

open Set Metric Topology unitInterval RelCWComplex

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Telescope

/-! ### The vertex subcomplex -/

section Vertex

variable {A : Type u} [TopologicalSpace A] [T2Space A] [CWComplex (univ : Set A)]

theorem eq_nil_of_fin_zero (y : Fin 0 → ℝ) : y = ![] := Subsingleton.elim _ _

/-- A `0`-cell `{v}` of a CW complex structured on its whole space is a subcomplex. -/
def vertexSubcomplex (j : cell (univ : Set A) 0) : Subcomplex (univ : Set A) :=
  CWComplex.Subcomplex.mk' _ {map 0 j ![]}
    (fun n => {i | (⟨n, i⟩ : Σ m, cell (univ : Set A) m) = ⟨0, j⟩})
    (by
      rintro n ⟨i, hi⟩
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hi
      cases eq_of_heq h
      rintro _ ⟨y, -, rfl⟩
      rw [eq_nil_of_fin_zero y]
      rfl)
    (by
      ext z
      simp only [mem_iUnion, mem_singleton_iff]
      constructor
      · rintro ⟨n, ⟨i, hi⟩, hz⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hi
        cases eq_of_heq h
        obtain ⟨y, -, rfl⟩ := hz
        rw [eq_nil_of_fin_zero y]
      · rintro rfl
        refine ⟨0, ⟨j, rfl⟩, ![], ?_, rfl⟩
        rw [← eq_nil_of_fin_zero 0]
        exact mem_ball_self one_pos)

theorem coe_vertexSubcomplex (j : cell (univ : Set A) 0) :
    (vertexSubcomplex j : Set A) = {map 0 j ![]} := rfl

end Vertex

end StableAdams.ArithmeticFractureSquare.Telescope
