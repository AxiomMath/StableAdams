module

public import StableAdams.Topology.CWComplex.Attachment.DiskAttachment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Vertex CW models

`HasVertexCWModel A a₀`: there is a Hausdorff space `B` with a CW structure `S` on all of `B`, a
`0`-cell `c` of `S`, and a based homotopy equivalence `(A, a₀) → (B, S.map 0 c ![])`. This is the
strengthening of `HasPointedCWType` in which the basepoint of the model is a vertex.

* `hasVertexCWModel_of_hasPointedCWType`: the vertex refinement
  (`cw_arbitrary_point_zero_cell_refinement`) of any CW model.
* `diskAttachCW_map_inl_zero`: in the disk attachment `diskAttachCW`, the old `0`-cell `Sum.inl j`
  is the image of the old vertex.
-/

open CategoryTheory Topology Set Metric StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP
  RelCWComplex

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### Vertex CW models -/

/-- A **vertex CW model** of `(A, a₀)`: a based homotopy equivalence from `(A, a₀)` to a Hausdorff
space with a CW structure on its whole space, at a `0`-cell of that structure. -/
def HasVertexCWModel (A : Type u) [TopologicalSpace A] (a₀ : A) : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B) (_ : T2Space B) (S : CWComplex (univ : Set B))
    (c : S.cell 0), Nonempty (BasedHomotopyEquiv A B a₀ (S.map 0 c ![]))

section Basic

variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]

/-- Every CW model can be refined so that its basepoint is a vertex. -/
theorem hasVertexCWModel_of_hasPointedCWType {p₀ : P} (h : HasPointedCWType P p₀) :
    HasVertexCWModel P p₀ := by
  obtain ⟨B, tB, hB, S, b, ⟨E⟩⟩ := h
  obtain ⟨S', ⟨j, hj⟩, -⟩ := cw_arbitrary_point_zero_cell_refinement S (mem_univ b)
  refine ⟨B, tB, hB, S', j, ?_⟩
  rw [hj]
  exact ⟨E⟩

end Basic

/-! ### Disk families: the old vertex remains the basepoint -/

section Disk

/-- In `diskAttachCW`, the old `0`-cell `Sum.inl j` is the image of the old vertex. -/
theorem diskAttachCW_map_inl_zero {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] {ι : Type u} {n : ι → ℕ}
    (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, W))
    (ha : ∀ i, range (a i) ⊆ (skeletonLT (univ : Set W) (n i : ℕ∞) : Set W))
    (j : cell (univ : Set W) 0) :
    (diskAttachCW a ha).map 0 (.inl j) ![] = diskBase a (map 0 j ![]) := rfl

end Disk

end StableAdams.ArithmeticFractureSquare.CWCat
