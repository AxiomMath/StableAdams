module

import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsInvariantGrade
public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateDiagram

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover StableAdams.SequentialDerivedCoequalizer
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open OrbitIndex.Ray
open private sgGrade from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationGrade
open private correctedIntegralGrade_invariant from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsInvariantGrade

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "R" => Constr.RF.obj Bpre
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "fGraded" => RankOneFractureZero.adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "f" => (fGraded).f
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "u" => uB (R).X.zeroGamma
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR

private abbrev integralGrade (G : GradedGamma.{1}) : G.E ⟶ liftedIntegerGamma :=
  gradeHom G ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt

private abbrev down : AsSmall.{1} Iterates ⥤ Iterates := AsSmall.down

private abbrev actionDiagram {B : GammaSpace.{1}} (α : B ⟶ B) :=
  down ⋙ iterateDiagram (GammaSpace.nablaMap α)

end StableAdams.PLocalStableAdamsConjecture
