module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.SelfEquivalenceZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.SegalComparison

@[expose] public section

/-!
# The strict rank-one square on the corrected Γ and literal May Q spaces

This is the square of Theorem 5.11 of Kitchloo on the corrected model
before passing from the literal May spectrum to the native even Picard model.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.EvenPicardSpectrum StableAdams.ArithmeticFractureSquare.Bar

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private unary fibreInclusion from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option quotPrecheck false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA
local notation "C" => gammaCylinder (𝟙 Z) m
local notation "tgt" => (mayRigSObjK (selfEqFixedSmash X)).X.zeroGraded
local notation "T" => (tgt).E
local notation "r₁" => RankOneFractureZero.rankOne
local notation "φ" => gammaInvariantExtension m j hj

private abbrev qZeroSSet (B : GammaSpace.{1}) : SSet.{1} :=
  PtSSet.toSSet.obj ((qFunctor.obj B.nabla).E 0)

private abbrev unaryToQ (B : GammaSpace.{1}) : unary.obj B ⟶ qZeroSSet B :=
  PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp B)

private theorem unaryToQ_natural {B B' : GammaSpace.{1}} (u : B ⟶ B') :
    unary.map u ≫ unaryToQ B' =
      unaryToQ B ≫ PtSSet.toSSet.map ((qFunctor.map (GammaSpace.nablaMap u)).f 0) := by
  have h := congrArg PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp_natural u)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- The top arrow includes the entire unary interval before the actual Q unit. -/
def placCorrectedRankOneUnaryToGammaOmegaSimplicial :
    placCorrectedRankOneUnaryInterval p q hpq ⟶ qZeroSSet C :=
  placCorrectedRankOneUnaryIntervalInclusion p q hpq ≫ unaryToQ C

/-- The lower arrow includes the literal rank-one May grade before the actual Q unit. -/
def placMayRankOneGradeToLiteralOmegaSimplicial :
    GradedGamma.fiber tgt 1 r₁ ⟶ qZeroSSet T :=
  fibreInclusion tgt r₁ ≫ unaryToQ T

private abbrev sphereBar := (selfEqRankMonoidAction X 1).actionCat.singNerve

private abbrev sphereBarInclusion : sphereBar p ⟶ unary.obj T :=
  (mayZeroSectionGammaRankMonoidBarIso X 1).hom ≫ mayZeroSectionGammaGradeInclusion X (unaryNatGrade 1)

/-- Kitchloo's lower arrow on the literal one-object sphere bar and May Q space. -/
def placRankOneSphereBarToLiteralOmegaSimplicial : sphereBar p ⟶ qZeroSSet T :=
  sphereBarInclusion p ≫ unaryToQ T

/-- The full strict square with the one-object sphere bar as its lower source. -/
theorem placCorrectedRankOneUnaryLiteralSphereSquare :
    placCorrectedRankOneUnaryToGammaOmegaSimplicial p q hpq ≫
      PtSSet.toSSet.map ((qFunctor.map (GammaSpace.nablaMap φ)).f 0) =
    placCorrectedRankOneUnaryToSphereBar p q hpq ≫ placRankOneSphereBarToLiteralOmegaSimplicial p := by
  let upper := placCorrectedRankOneUnaryIntervalInclusion p q hpq
  let left := placCorrectedRankOneUnaryToSphereBar p q hpq
  let lower := sphereBarInclusion p
  let F₀ := PtSSet.toSSet.map ((qFunctor.map (GammaSpace.nablaMap φ)).f 0)
  have natural : unary.map φ ≫ unaryToQ T = unaryToQ C ≫ F₀ := unaryToQ_natural φ
  have restriction : left ≫ lower = upper ≫ unary.map φ :=
    placCorrectedRankOneUnaryToSphereBar_inclusion p q hpq
  change (upper ≫ unaryToQ C) ≫ F₀ = left ≫ lower ≫ unaryToQ T
  rw [Category.assoc upper, ← natural, ← Category.assoc upper, ← restriction, Category.assoc]

/-- The realized square with the strict upper, lower, left, and right maps. -/
theorem placCorrectedRankOneUnaryLiteralSphereSquare_realized :
    (placGammaCylinderOmegaToLiteralMay p q hpq).comp
        (SSet.toTop.map (placCorrectedRankOneUnaryToGammaOmegaSimplicial p q hpq)).hom =
      (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom.comp
        (SSet.toTop.map (placCorrectedRankOneUnaryToSphereBar p q hpq)).hom := by
  have h := congrArg (fun k => (SSet.toTop.map k).hom)
    (placCorrectedRankOneUnaryLiteralSphereSquare p q hpq)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

end StableAdams.PLocalStableAdamsConjecture
