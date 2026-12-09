module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarRank
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarComparison
public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBar

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover StableAdams.SequentialDerivedCoequalizer
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open OrbitIndex.Ray
open private actionDiagram from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarRank
open private originalBarIso correctedBarIso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarComparison

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "f" => (RankOneFractureZero.adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).f
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "u" => uB (Constr.RF.obj Bpre).X.zeroGamma
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR

private abbrev markedVertexIndex : AsSmall.{1} Iterates :=
  largePair.obj (AsSmall.up.obj WalkingParallelPair.one)

end StableAdams.PLocalStableAdamsConjecture
