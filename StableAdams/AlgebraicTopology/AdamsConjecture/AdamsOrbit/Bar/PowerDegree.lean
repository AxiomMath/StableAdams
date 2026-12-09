module

public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.DerivedCoequalizerIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneUpstreamIntegralRank
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
private abbrev H := liftedIntegerGamma.nabla

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (r : ℕ)
private abbrev src := iterateBarFunctor.obj (iterateDiagram ((CategoryTheory.End.of (fractureAdamsOperation p q) ^ r).asHom))

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
