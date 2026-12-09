module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.PowerClassifier
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.RankDegree
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.Rank
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.PowerMap
public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.PowerDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.PowerClassifier
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.MonoidBarCollapse

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private powered from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.PowerClassifier
open private constantRank from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.RankDegree
open private markRank from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.Rank
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.OrderedStableSuspension
open private down from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.PowerMap

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (r : ℕ)
private abbrev F := iterateDiagram (powered p q r).asHom

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
