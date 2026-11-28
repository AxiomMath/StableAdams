module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.Generator
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

def kuOrbitRankEquivClosed :
    (homotopyOrbits (fractureAdamsOperation p q) : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{1}).stableHomotopyGroup 1 ≃+ ℤ :=
  kuOrbitRankEquivMarked p q hpq (closedVertex p q hpq) (closedClosing p q hpq)

def homotopyOrbitPiOneGenerator : (homotopyOrbits (fractureAdamsOperation p q) : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{1}).stableHomotopyGroup 1 :=
  kuOrbitGeneratorAtBasePoint p q (closedVertex p q hpq) (closedClosing p q hpq)

theorem homotopyOrbitPiOneGenerator_eq : homotopyOrbitPiOneGenerator p q hpq = closedGenerator p q hpq := rfl

theorem kuOrbitRankEquivClosed_generator :
    kuOrbitRankEquivClosed p q hpq (homotopyOrbitPiOneGenerator p q hpq) = 1 :=
  kuOrbitRankEquivMarked_generator p q hpq (closedVertex p q hpq) (closedClosing p q hpq)

end StableAdams.PLocalStableAdamsConjecture
