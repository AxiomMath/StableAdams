module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockDiagonalAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CubeFamily.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cube family and the block-diagonal row action

`cubeF_smul`: at a fixed cube parameter `s`, the cube family intertwines the block-diagonal row
action on block strings with the blockwise row action (from `cubeF_lin`).
-/

open Topology MulOpposite Matrix unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n : ℕ} (d : Fin n → ℕ) (s : Par n)

theorem cubeF_smul (g : (BGL d)ᵐᵒᵖ) (x : BStr d) :
    cubeF d (g • x, s) = OnePoint.map (fun w : BVec d => fun b => rowLin (unop g b) (w b)) (cubeF d (x, s)) :=
  cubeF_lin d (fun b => rowLin (unop g b)) x s

end StableAdams.ArithmeticFractureSquare.Coherent
