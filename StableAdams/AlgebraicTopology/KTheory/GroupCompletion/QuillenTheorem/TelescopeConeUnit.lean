module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeCone
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeConeComponents
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope cone at stage `0` is the strict Γ-unit at level one

* **`epsOne_natural`** (generic): for a strict continuous permutative functor `F : P → Q`, the
  rank-one identification `epsOne : 𝒜(𝟏) → 𝒜` is natural:
  `mayMapAt F 𝟏 ⋙ epsOne Q = epsOne P ⋙ F`;
* **`unitA_eq`**: `unitA` is literally `arrowOf unitF`;
* **`unitΓ_one_square`**: through the isomorphisms `oneSingIso : B_sing 𝒜(𝟏) ≅ B_sing 𝒜`, the
  level-one component of the strict unit `unitΓ : KGeom ⟶ sGamma` is the zeroth telescope stage:
  `B_sing(unitΓ at 𝟏) ≫ oneSingIso = oneSingIso ≫ B_sing(stage 0)` (`unitOne`, `unitOne_eq_unitΓ`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- **Naturality of the rank-one identification** in strict continuous permutative functors. -/
theorem epsOne_natural {P Q : ContPermCat.{0}} (F : ContPermFunctor P Q) :
    (arrowOf (mayMapAt F (FinPt.of 1))).comp (epsOne Q) = (epsOne P).comp (arrowOf F) :=
  ContArrowFunctor.ext' rfl rfl

theorem unitA_eq : arrowOf unitF = unitA := rfl

/-- The level-one component of the strict unit, as a map of singular nerves. -/
abbrev unitOne : (mayContPermCat uContPermCat (Fin 2) 0).toContArrowCat.singNerve ⟶
    (mayContPermCat sContPermCat (Fin 2) 0).toContArrowCat.singNerve :=
  (arrowOf (mayMapAt unitF (FinPt.of 1))).singNerveMap

theorem unitOne_eq_unitΓ : PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1)) = unitOne := rfl

/-- **The strict unit at level one is the zeroth telescope stage.** -/
theorem unitΓ_one_square :
    unitOne ≫ (oneSingIso sContPermCat).hom = (oneSingIso uContPermCat).hom ≫ (stageF 0).singNerveMap := by
  change (arrowOf (mayMapAt unitF (FinPt.of 1))).singNerveMap ≫ (epsOne sContPermCat).singNerveMap =
    (epsOne uContPermCat).singNerveMap ≫ (stageF 0).singNerveMap
  have e := congrArg ContArrowFunctor.singNerveMap (epsOne_natural unitF)
  rw [stageF_zero]
  exact ((ContArrowFunctor.singNerveMap_comp _ _).symm.trans e).trans (ContArrowFunctor.singNerveMap_comp _ _)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
