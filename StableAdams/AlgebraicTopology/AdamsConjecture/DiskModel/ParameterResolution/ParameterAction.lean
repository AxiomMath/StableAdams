module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Parameters: reindexing and the flip

The rank-`i` parameter space is `Par i` (cluster radii), with the parameter tensor `blockU`. Here:

* `permPar_one`, **`permPar_mul`**: reindexing parameters along permutations is a right action;
* **`blockU_flip`**: `blockU s t` is `blockU t s` reindexed along `finAddFlip`.
-/

open unitInterval StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ}

theorem permPar_one (s : Par n) : permPar 1 s = s := rfl

/-- **Reindexing parameters is a right action.** -/
theorem permPar_mul (e f : Equiv.Perm (Fin n)) (s : Par n) : permPar (e * f) s = permPar f (permPar e s) := rfl

variable {a b : ℕ}

/-- **The flip of block-diagonal parameters.** -/
theorem blockU_flip (s : Par a) (t : Par b) (j k : Fin (a + b)) :
    blockU s t j k = blockU t s (finAddFlip j) (finAddFlip k) := by
  refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j <;> refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k <;>
    simp only [blockU, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd, Fin.addCases_left, Fin.addCases_right]

end StableAdams.ArithmeticFractureSquare.Coherent
