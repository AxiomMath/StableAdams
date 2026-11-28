module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv
public import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture
open private secReal frac from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv

private abbrev markedLine (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (J : Vec 1) :=
  secReal (RF.obj (frac p q)) 1 J (zeroRS 1)

end StableAdams.PLocalStableAdamsConjecture
