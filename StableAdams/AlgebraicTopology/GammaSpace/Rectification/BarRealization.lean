module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.CircleRestriction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinates of the rows of the power diagram

For a `T`-algebra `C`, the power diagram `R C` has rows `(R C)(𝐧) = Cⁿ`.

* `rowS C X`: the row `Cⁿ` as a simplicial set, and `rowCoord X i : Cⁿ ⟶ C` its coordinates;
* `zEHom X e`: the coordinate indexed by an element `e` of `𝐧 = {0, …, n}`; it is the unit map
  `oneHom` at the basepoint `0` (`zEHom_zero`) and `rowCoord X i` at `i.succ` (`zEHom_succ`);
* `labAct_rowCoord`: the identity-labelled action of a based map `α` followed by the coordinate `j`
  is the ordered product `lpHom` of the coordinates over the fibre `fibL α j`.

Universe-general: the label universe is an arbitrary `u`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.BEOp

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification

variable {C : Tmonad.{u}.Algebra}

/-- The row `Cⁿ = (R C)(𝐧)`. -/
abbrev rowS (C : Tmonad.{u}.Algebra) (X : FinPt) : SSet.{u} := toSSet.obj ((powerDiagram.obj C).A.obj.obj ⟨X⟩)

/-- The coordinate `pr_i : Cⁿ → C`. -/
def rowCoord (X : FinPt) (i : Fin X.n) : rowS C X ⟶ U C where
  app k := TypeCat.ofHom fun z => (z : Fin X.n → C.A.obj k) i

/-- The coordinate indexed by `𝐧 = {0, …, n}` (the basepoint at `0`). -/
def zEHom (X : FinPt) (e : X.Elt) : rowS C X ⟶ U C where
  app k := TypeCat.ofHom fun z => zE (z : Fin X.n → C.A.obj k) e
  naturality k l θ := by
    ext z
    exact (zE_comp z (C.A.map θ).toFun (C.A.map θ).map_point e)

lemma zEHom_zero (X : FinPt) : zEHom (C := C) X 0 = oneHom C (rowS C X) := by
  ext k z
  change zE (z : Fin X.n → C.A.obj k) 0 = lp C k []
  exact (zE_zero (S := C.A.obj k) (z : Fin X.n → C.A.obj k)).trans (lp_nil k).symm

lemma zEHom_succ (X : FinPt) (i : Fin X.n) : zEHom (C := C) X i.succ = rowCoord X i := by
  ext k z
  exact zE_succ _ i

/-- **The identity-labelled action followed by a coordinate is the ordered product over the
fibre.** -/
theorem labAct_rowCoord {X Y : FinPt} (α : X ⟶ Y) (j : Fin Y.n) :
    labAct (powerDiagram.obj C) α ≫ rowCoord Y j = lpHom ((fibL α j).map (zEHom X)) := by
  ext ⟨⟨q⟩⟩ z
  refine (labAct_powerDiagram C α q z j).trans ?_
  change _ = lp C (op ⦋q⦌) (((fibL α j).map (zEHom X)).map fun g => g.app _ z)
  erw [List.map_map]
  rfl

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
