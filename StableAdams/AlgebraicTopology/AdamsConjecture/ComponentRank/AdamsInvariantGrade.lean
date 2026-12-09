module

import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsOrbitsJHomomorphism
public import Mathlib.Data.Nat.Notation
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.CoefficientDoubling
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsOrbitsJHomomorphism

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.AlgebraicPermutativeCategories
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace StableAdams.PLocalStableAdamsConjecture

open private namedOrbit_rank_leg from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsOrbitsJHomomorphism

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA

private abbrev integralGrade (G : GradedGamma.{1}) : G.E ⟶ liftedIntegerGamma :=
  gradeHom G ≫ natGradeLiftIso.hom ≫ liftedLegacyNatToInt

private theorem integralGrade_natural {G H : GradedGamma.{1}} (f : GradedHom G H) :
    f.f ≫ integralGrade H = integralGrade G := by
  unfold integralGrade
  rw [← Category.assoc, gradeHom_natural]

private theorem correctedIntegralGrade_invariant :
    m ≫ integralGrade (originalRFZeroGradedGamma Bpre X hR) =
      integralGrade (originalRFZeroGradedGamma Bpre X hR) := by
  let k := integralGrade (mayRigSObjK (selfEqFixedSmash X)).X.zeroGraded
  have h : j ≫ k = integralGrade (originalRFZeroGradedGamma Bpre X hR) :=
    integralGrade_natural (rfZeroRigidBarMayClassifier_graded Bpre X hR)
  rw [← h, ← Category.assoc, hj]

end StableAdams.PLocalStableAdamsConjecture
