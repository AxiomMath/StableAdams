module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HigherHomotopyLocalizedRow

@[expose] public section
open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

open StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.Serre
open private secReal frac from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.ClassicalRowHomotopyEquiv

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

include hpq in
theorem placMarkedRFSection_rankOne_piHigher_subsingleton (J : Vec 1) (hm : Iv J 0 = 1) (k : ℕ)
    (x : secReal (RF.obj (frac p q)) 1 J (zeroRS 1)) :
    Subsingleton (Additive (HomotopyGroup (Fin (k+3)) _ x)) := by
  let e := placMarkedRFSection_classicalRealEquiv p q hpq 1 J (zeroRS 1)
  have := placMarkedGLPLSection_rankOne_piHigher_subsingleton p J hm k (e.toFun x)
  exact (homotopyEquivHomotopyGroupMulEquiv e x (k+3)).toAdditive.injective.subsingleton

end StableAdams.PLocalStableAdamsConjecture
