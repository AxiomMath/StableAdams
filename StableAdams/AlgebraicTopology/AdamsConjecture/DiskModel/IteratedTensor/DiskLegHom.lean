module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffQuotient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The leg `a` and the tensor

`aB_tens`, `aK_tens`, `aT_tens`: on `ZQB`, `ZK` and `ZT`, the leg `a` carries the tensor to the
actual realized tensor `dglBlock.tXR` (from `aPre_tens`).
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {M M' : ℕ}

theorem aB_tens (z : ZQB M) (z' : ZQB M') :
    aB (tensB z z') = dglBlock.tXR (M + 1) (M' + 1) (aB z) (aB z') := by
  induction z using Quot.ind with
  | mk p =>
    induction z' using Quot.ind with
    | mk p' => exact aPre_tens p p'

theorem aK_tens (z : ZK M) (z' : ZK M') :
    aK (tensK z z') = dglBlock.tXR (M + 1) (M' + 1) (aK z) (aK z') :=
  aB_tens (show ZQB M from z) (show ZQB M' from z')

theorem aT_tens (w : ZT M) (w' : ZT M') :
    aT (tensT w w') = dglBlock.tXR (M + 1) (M' + 1) (aT w) (aT w') := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    induction w' using T2Quotient.inductionOn with
    | h z' => exact aK_tens z z'

end StableAdams.ArithmeticFractureSquare.Coherent
