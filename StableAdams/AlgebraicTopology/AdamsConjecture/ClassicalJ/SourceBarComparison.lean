module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.SourceComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Restriction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar

namespace StableAdams.PLocalStableAdamsConjecture

theorem originalJSelectedCorrectedBarIso_eq_markedSelectedIso_zeroSectionToZeroRigidBarIso
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    originalJSelectedCorrectedBarIso p q hpq =
      (markedSelectedIso p q hpq).symm ≪≫ zeroSectionToZeroRigidBarIso
        (arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p)
          (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
        (singularLocalTwoSphere p) (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq) := rfl

end StableAdams.PLocalStableAdamsConjecture
