module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegPreSpace
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.BlockDiagonalMove
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The transpose-inverse and the frame label at the identity

`trInvN_one`: the inverse transpose `trInvN` of the identity matrix is the identity.
`aLab_one`: the frame label `aLab c` of the identity frame is `1`.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.Graded CategoryTheory unitInterval
  GradedPermCat Set
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates Matrix StableAdams.PolarDeformationRetraction
open StableAdams.SimplicialSpaceRealization (MCone mcBase smashOf smashMk smashBase KSmash MSmash)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable (m : ℕ)

variable {m}

theorem trInvN_one {κ : Type*} [Fintype κ] [DecidableEq κ] : trInvN (1 : GL κ ℂ) = 1 :=
  Units.ext (by
    show ((((1 : GL κ ℂ)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ))ᵀ = 1
    rw [inv_one, Units.val_one, Matrix.transpose_one])

theorem aLab_one (c : CompP m) : aLab c 1 = 1 := by
  unfold aLab
  rw [inv_one, reindexG_one, map_one]
  rfl

end StableAdams.ArithmeticFractureSquare.Coherent
