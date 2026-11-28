module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.SubdivisionComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialDerivedCoequalizer StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open private qZeroSSet unaryToQ from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private original from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
open private upperClass from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
open private map_piOne_of_weak from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.SubdivisionComparison
open private spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "C" => gammaCylinder (𝟙 Z) m

private abbrev comparison : spaceHo.obj (qZeroSSet C) ⟶ spaceHo.obj (zeroSSet.obj (original p q)) :=
  (derivedZeroSpaceFacIso.app (C).nabla).inv ≫
    derivedZeroSpace.map (placNamedOrbitToGammaCylinderIso p q hpq).inv ≫
    (derivedZeroSpaceFacIso.app (original p q)).hom

private theorem exists_comparison :
    ∃ f : qZeroSSet C ⟶ zeroSSet.obj (original p q), spaceHo.map f = comparison p q hpq := by
  let _ : SSet.KanComplex (zeroSSet.obj (original p q)) :=
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (original p q)).1 0
  exact representative_into_kan (comparison p q hpq)

/-- The named-to-corrected spectral comparison has an actual inverse-direction map of Q zero spaces. -/
def placGammaCylinderOmegaToOriginalOrbitSimplicial : qZeroSSet C ⟶ zeroSSet.obj (original p q) :=
  (exists_comparison p q hpq).choose

local notation "U" => placCorrectedRankOneUnaryToGammaOmegaSimplicial p q hpq
local notation "W" => placGammaCylinderOmegaToOriginalOrbitSimplicial p q hpq

end StableAdams.PLocalStableAdamsConjecture
