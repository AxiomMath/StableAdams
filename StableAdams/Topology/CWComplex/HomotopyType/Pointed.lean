module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.HomotopyType.WhiskerVertexModel
import StableAdams.Topology.Homotopy.Telescope.CofibrationSequence
import StableAdams.Topology.CWComplex.HomotopyType.RefinementVertexModel

@[expose] public section

/-!
# From ambient-subset CW type to whole-carrier pointed CW type

This file gives the bridge between the unpointed ambient-subset predicate `CWHEP.HasCWType` (a homotopy
equivalence with a CW subset of a Hausdorff space) and the whole-carrier pointed predicate
`Telescope.HasPointedCWType` (a based homotopy equivalence with a Hausdorff space carrying a CW
structure on its whole carrier), including the based direction.

* `hasPointedCWType_of_hasCWType`: a well-pointed space of Hausdorff CW type has pointed Hausdorff
  CW type, with the basepoint of the model a `0`-cell (`hasPointedCWType_zeroCell_of_hasCWType`):
  the zero-vertex model gives a based equivalence with a CW subset `C ⊆ Z` whose basepoint is a
  `0`-cell; the CW structure of `C` is transported to the whole subtype (`Whisker.subtypeCW`).
* `hasCWType_of_hasPointedCWType`: conversely, forgetting the basepoint.
-/

open Set Topology StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR

universe u

namespace StableAdams.ArithmeticFractureSquare.CWHEP.PointedCWHomotopyType

/-- A based homotopy equivalence is in particular a homotopy equivalence. -/
def BasedHomotopyEquiv.toHomotopyEquiv {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ : A} {b₀ : B} (e : BasedHomotopyEquiv A B a₀ b₀) : ContinuousMap.HomotopyEquiv A B where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := ⟨e.left.toHomotopy⟩
  right_inv := ⟨e.right.toHomotopy⟩

/-- **The based direction, with the basepoint a `0`-cell of a whole-carrier CW structure.** -/
theorem hasPointedCWType_zeroCell_of_hasCWType {X : Type u} [TopologicalSpace X] {x₀ : X}
    (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hXc : HasCWType X) :
    ∃ (B : Type u) (_ : TopologicalSpace B) (_ : T2Space B)
      (S : Topology.CWComplex (univ : Set B)) (b₀ : B) (j : S.cell 0),
      S.map 0 j ![] = b₀ ∧ Nonempty (BasedHomotopyEquiv X B x₀ b₀) := by
  obtain ⟨Z, _, _, C, S, c, j, hj, ⟨e⟩⟩ := well_pointed_cw_zero_vertex_model hX hXc
  let _ : Topology.CWComplex C := S
  refine ⟨C, inferInstance, inferInstance, Whisker.subtypeCW C, c, j, ?_, ⟨e.symm⟩⟩
  exact Subtype.ext ((Whisker.subMap_val C 0 j (by simp)).trans hj)

/-- **`HasCWType` ⇒ `HasPointedCWType`** for well-pointed spaces. -/
theorem hasPointedCWType_of_hasCWType {X : Type u} [TopologicalSpace X] {x₀ : X}
    (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hXc : HasCWType X) : HasPointedCWType X x₀ := by
  obtain ⟨B, _, _, S, b₀, -, -, he⟩ := hasPointedCWType_zeroCell_of_hasCWType hX hXc
  exact ⟨B, inferInstance, inferInstance, S, b₀, he⟩

/-- **`HasPointedCWType` ⇒ `HasCWType`**, forgetting the basepoint. -/
theorem hasCWType_of_hasPointedCWType {X : Type u} [TopologicalSpace X] {x₀ : X}
    (h : HasPointedCWType X x₀) : HasCWType X := by
  obtain ⟨B, _, _, S, b₀, ⟨e⟩⟩ := h
  exact ⟨B, inferInstance, inferInstance, univ, S,
    ⟨(BasedHomotopyEquiv.toHomotopyEquiv e).trans (Homeomorph.Set.univ B).symm.toHomotopyEquiv⟩⟩

end StableAdams.ArithmeticFractureSquare.CWHEP.PointedCWHomotopyType
