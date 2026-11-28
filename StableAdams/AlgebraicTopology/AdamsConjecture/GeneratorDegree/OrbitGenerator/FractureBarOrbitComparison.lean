module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparisonAtBasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

/-- J's r11 orbit iso at the marks, at `X := singularLocalTwoSphere p`, with the section supplied
directly by r27 `isSectioned_reedyFibrant_arithmeticFractureBGL` (source c69a5697…, olean f380fc14…). -/
def jOrbitIsoConcrete (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) :=
  jOrbitIsoAtBasePoint p q hpq (singularLocalTwoSphere p) (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)

end StableAdams.PLocalStableAdamsConjecture
