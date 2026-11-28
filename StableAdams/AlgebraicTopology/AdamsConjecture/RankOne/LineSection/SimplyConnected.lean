module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.HigherEM StableAdams.RankOneFiberDegree StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus TauCeti
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
open private classicalGL secReal from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (J : Vec 1)

include hpq in
theorem placMarkedRFUnary_simplyConnected : SimplyConnectedSpace (line p q J) := by
  let _ : SimplyConnectedSpace (secReal (classicalGL p) 1 J (zeroRS 1)) :=
    plTop_section_simplyConnected p analyticBaseVertex J (zeroRS 1)
  exact (placMarkedRFSection_classicalRealEquiv p q hpq 1 J (zeroRS 1)).simplyConnectedSpace

end StableAdams.PLocalStableAdamsConjecture
