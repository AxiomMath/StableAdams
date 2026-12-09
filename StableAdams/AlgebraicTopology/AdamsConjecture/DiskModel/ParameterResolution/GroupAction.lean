module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.ParameterAction
public import Mathlib.Topology.LocallyConstant.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The permutation representation of the labels on parameters

`ParAct D` is the permutation representation of the labels of graded topological permutative data
`D` on parameters:

* `ρ i : G_i →* Σ_i`, locally constant;
* the basepoint of `Dⁱ` is fixed by `G_i`;
* `ρ` sends the label tensor `tG` to the block sum of permutations.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- The permutation representation of the labels on parameters. -/
structure ParAct (D : GradedTopData) where
  ρ : ∀ i, D.G i →* Equiv.Perm (Fin i)
  lc : ∀ i, IsLocallyConstant (ρ i)
  pt_fix : ∀ i (g : D.G i), D.act i (D.pt i) g = D.pt i
  ρ_tG : ∀ i j (g : D.G i) (h : D.G j),
    ρ (i + j) (D.tG i j g h) = Equiv.Perm.blockSum₂ (ρ i g) (ρ j h)

variable {D : GradedTopData} (A : ParAct D)

end StableAdams.ArithmeticFractureSquare.Coherent
