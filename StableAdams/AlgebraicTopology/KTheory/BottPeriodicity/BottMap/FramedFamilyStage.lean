module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Stage
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The right leg of the framed stage at every telescope stage `k`

For the framed stages `frStage k m : W_m → 𝒯fr` (objects `(k, ⟨m, V⟩)`, virtual rank `m − k`,
`rank_frStage`):

* **`frStageK_right`**: `B frStage_k ≫ frTelMap = rightLeg m ≫ Sing(stgGC k m)` (`frStage_tel`,
  `idSingIso_natural`).

At `k = m` the frame objects have virtual rank `0`: the base component of the telescope.
-/

noncomputable section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Limits StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.GammaSpaceHomotopyTheory ContArrowFunctor

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct

variable (k m : ℕ)

theorem frStageK_right :
    (frStage k m).singNerveMap ≫ frTelMap = rightLeg m ≫ TopCat.toSSet.map (TopCat.ofHom (stgGC k m)) := by
  rw [frTelMap, ← Category.assoc, ← ContArrowFunctor.singNerveMap_comp, frStage_tel,
    ContArrowFunctor.singNerveMap_comp, Category.assoc, idSingIso_natural, rightLeg, Category.assoc]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct
