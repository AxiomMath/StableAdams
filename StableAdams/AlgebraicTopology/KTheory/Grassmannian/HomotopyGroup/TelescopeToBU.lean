module

import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.AlgebraicPermutativeCategories.RankLocal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture
open private integerSS buLocal from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
open private liftedHo from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.LevelOneUnit
private abbrev sg (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
private abbrev S {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :=
  TopCat.toSSet.map (TopCat.ofHom f)
private abbrev stable : C(Tel,BUst) := ⟨toStable,continuous_toStable⟩

end StableAdams.PLocalStableAdamsConjecture
