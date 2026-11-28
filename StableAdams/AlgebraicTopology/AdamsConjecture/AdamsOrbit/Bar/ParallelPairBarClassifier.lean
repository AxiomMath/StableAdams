module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateInclusion
public import Mathlib.CategoryTheory.Functor.Basic
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateDiagram
public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.ULift

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open WalkingParallelPair WalkingParallelPairHom

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open private derivedIncl from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateInclusion

private abbrev atOne := largePair.obj (AsSmall.up.obj one)
private abbrev downNat : AsSmall.{1} Iterates ⥤ Iterates := AsSmall.down

variable (F : Iterates ⥤ Spectrum.{1})

private abbrev X : WalkingParallelPair ⥤ Stable.{1} := parallelPairToIterates ⋙ F
private abbrev QX : WalkingParallelPair ⥤ Stable.{1} := X F ⋙ qFunctor
private abbrev qPairUnit : X F ⟶ QX F := Functor.whiskerLeft (X F) qUnitNat

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
private abbrev markedF := iterateDiagram (fractureAdamsOperation p q : Spectrum.Hom _ _)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
