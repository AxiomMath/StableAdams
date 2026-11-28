module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarRank
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarRank
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Spectrum
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.Equivalence

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.SectionedFibrationClassification.CBar StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open OrbitIndex.Ray
open private actionDiagram from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarRank
open private originalBarIso correctedBarIso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarComparison

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA

/-- The reduced action bar of the literal invariant corrected Γ row. -/
abbrev placCorrectedActionBar : Spectrum.{1} := barSpectrum (actionDiagram m)

end StableAdams.PLocalStableAdamsConjecture
