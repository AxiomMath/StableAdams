module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq

@[expose] public section

open CategoryTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
  (J : Vec 1) (hJ : Iv J 0 = 1)

/-- The actual marked Adams restriction on the localized rank-one line. -/
abbrev placMarkedLocalizedLineEnd : C(line p q J,line p q J) :=
  (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom

variable (y : line p q J)

end StableAdams.PLocalStableAdamsConjecture
