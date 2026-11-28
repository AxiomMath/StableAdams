module

import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup
public import Mathlib.Data.Nat.Notation
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateBarHomotopy
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.FreeSequentialSpectra
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.Coherent
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
open private reindexIso from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer
open private markedGrade from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
private abbrev a := (fractureAdamsOperation p q : Spectrum.Hom _ _)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
