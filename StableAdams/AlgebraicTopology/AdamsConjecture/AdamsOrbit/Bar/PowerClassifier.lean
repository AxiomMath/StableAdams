module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup
public import Mathlib.Data.Nat.Notation
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private markedGrade from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (r : ℕ)
private abbrev a : End (markedGrade p q).E.nabla := .of (fractureAdamsOperation p q)
private abbrev powered : End (markedGrade p q).E.nabla := a p q ^ r

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
