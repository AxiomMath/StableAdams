module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.WhiskeredSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffQuotient
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The whiskered Hausdorff pointed face-fusion object

`ZW M = Wh (ZT M) (ptT M)` (the whisker of `ZT`), with basepoint the free end.

* `gPreP_tens`, `tensB_act`, `tensK_act`, **`tensT_act`**: the tensor intertwines the frame actions with the block-sum
  frame;
* `ZW`, `ptW`, `ZW_t2`, `ZW_cg`: the whiskered object and its basepoint; it is Hausdorff and
  compactly generated.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

/-! ### The tensor intertwines the frame actions -/

variable {M M' : ℕ}

theorem gPreP_tens (g : GL (Fin (M + 1)) ℂ) (h : GL (Fin (M' + 1)) ℂ) (p : PreP M) (p' : PreP M') :
    preTens (gPreP g p) (gPreP h p') = gPreP (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (g, h)) (preTens p p') := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  obtain ⟨c', ⟨u', x'⟩, s'⟩ := p'
  show (⟨compTens c c', ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (g * u, h * u'), _), _)⟩ : PreP (M + 1 + M')) =
    ⟨compTens c c', ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (g, h) *
      StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u'), _), _)⟩
  rw [← map_mul, Prod.mk_mul_mk]
  rfl

theorem tensB_act (g : GL (Fin (M + 1)) ℂ) (h : GL (Fin (M' + 1)) ℂ) (z : ZQB M) (z' : ZQB M') :
    tensB (gZB g z) (gZB h z') = gZB (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (g, h)) (tensB z z') := by
  induction z using Quot.ind with
  | mk p =>
    induction z' using Quot.ind with
    | mk p' => exact congrArg (Quot.mk _) (gPreP_tens g h p p')

theorem tensK_act (z : ZK M) (z' : ZK M') (g : GL (Fin (M + 1)) ℂ) (h : GL (Fin (M' + 1)) ℂ) :
    tensK (actK z g) (actK z' h) = actK (tensK z z') (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (g, h)) := by
  show tensB (gZB g⁻¹ _) (gZB h⁻¹ _) = gZB (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (g, h))⁻¹ _
  rw [tensB_act, ← map_inv, Prod.inv_mk]
  rfl

/-- **The tensor intertwines the frame actions with the block-sum frame.** -/
theorem tensT_act (w : ZT M) (w' : ZT M') (g : GL (Fin (M + 1)) ℂ) (h : GL (Fin (M' + 1)) ℂ) :
    tensT (actT w g) (actT w' h) = actT (tensT w w') (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (g, h)) := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    induction w' using T2Quotient.inductionOn with
    | h z' =>
      show tensT (actT (tM z) g) (actT (tM z') h) = actT (tensT (tM z) (tM z')) _
      rw [actT_tM, actT_tM, tensT_tM, tensT_tM, actT_tM, tensK_act]

/-! ### The whiskered object -/

/-- **The whiskered Hausdorff pointed face-fusion object.** -/
abbrev ZW (M : ℕ) : Type := Wh (ptT M)

/-- The basepoint: the free end of the whisker. -/
def ptW (M : ℕ) : ZW M := whEnd (ptT M)

instance ZW_t2 (M : ℕ) : T2Space (ZW M) := wh_t2

instance ZW_cg (M : ℕ) : UCompactlyGeneratedSpace.{0} (ZW M) := wh_cg

end StableAdams.ArithmeticFractureSquare.Coherent
