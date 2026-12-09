module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.ConeMappingSpace
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Span
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Membership II from its level-one necklace instances

* `ReplMapRNeck`: the level-one necklace instances of the right-mapping test `ReplMapR`;
* `replMapR_of_neck`: `ReplMapR` follows from `ReplMapRNeck` (the right-cone instances are
  `replMapR_cone`).
-/

open CategoryTheory Simplicial

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

/-- The necklace instances of Membership II at level one. -/
def ReplMapRNeck : Prop :=
  ∀ S : StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory.NShape, WContr (SM Lq.{u} ℓq (.neckI S, 1))

/-- **`ReplMapR` from its level-one necklace instances.** -/
theorem replMapR_of_neck (h : ReplMapRNeck.{u}) : ReplMapR.{u} :=
  replMapR_of_one fun i => match i with
    | .neckI S => h S
    | .coneI n => replMapR_cone n

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
