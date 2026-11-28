module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.SelfEquivalenceZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.GammaMappingCylinderZeroSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.EvenPicardHalfRank

@[expose] public section

/-!
# The strict square of imp on the two actual rank-one Q components
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private qZeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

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
local notation "T" => mayZeroSectionGamma X
local notation "F" => GammaSpace.nablaMap (gammaInvariantExtension m j hj)

private abbrev sourceRankOne :=
  {x : SSet.toTop.obj (qZeroSSet C) //
    placGammaCylinderOmegaComponentRank p q hpq (ZerothHomotopy.mk x) = 1}

private abbrev targetRankOne :=
  {x : SSet.toTop.obj (qZeroSSet T) //
    placLiteralMayOmegaComponentRank p (ZerothHomotopy.mk x) = 1}

/-- The strict realized classifier preserves every signed rank. -/
theorem placGammaCylinderOmegaToLiteralMay_rank (x : SSet.toTop.obj (qZeroSSet C)) :
    placLiteralMayOmegaComponentRank p
        (ZerothHomotopy.mk (placGammaCylinderOmegaToLiteralMay p q hpq x)) =
      placGammaCylinderOmegaComponentRank p q hpq (ZerothHomotopy.mk x) := by
  let c := ZerothHomotopy.mk x
  let f := PtSSet.toSSet.map ((qFunctor.map F).f 0)
  let r := placDerivedZeroComponentEquiv (C).nabla (piZeroRealizationEquiv (qZeroSSet C) c)
  change mayZeroSectionSpectrumIntegralRankEquiv X (placDerivedZeroComponentEquiv (T).nabla
    (piZeroRealizationEquiv (qZeroSSet T) (zerothMap (SSet.toTop.map f).hom c))) =
      placGammaCylinderPiZeroRankEquiv p q hpq r
  rw [piZeroRealizationEquiv_naturality, ← placDerivedZeroComponentEquiv_natural F]
  have hF := ConcreteCategory.congr_hom (stableHomotopyGroupHoMap_ofSpectrumMap 0 F) r
  have hComp := ConcreteCategory.congr_hom (stableHomotopyGroupHoMap_comp 0 (Ho.map F) (mayToEvenPicardHo p)) r
  calc
    _ = evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p) (stableHomotopyGroupMap F 0 r)) :=
      (placMayRoof_virtualRank p _).symm
    _ = evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (placGammaCylinderJ p q hpq) r) := by
      exact congrArg (evenStableIntegerRank p)
        ((congrArg (stableHomotopyGroupHoMap 0 (mayToEvenPicardHo p)) hF.symm).trans hComp.symm)
    _ = _ := placGammaCylinderJ_intrinsicRank p q hpq r

/-- The actual right arrow between the two rank-one components. -/
def placGammaCylinderOmegaRankOneToLiteralMayRankOne :
    C(sourceRankOne p q hpq, targetRankOne p) := by
  let f := placGammaCylinderOmegaToLiteralMay p q hpq
  have h (x : sourceRankOne p q hpq) :
      placLiteralMayOmegaComponentRank p (ZerothHomotopy.mk (f x.val)) = 1 :=
    (placGammaCylinderOmegaToLiteralMay_rank p q hpq x.val).trans x.property
  exact ⟨fun x => ⟨f x.val, h x⟩, (f.continuous.comp continuous_subtype_val).subtype_mk h⟩

end StableAdams.PLocalStableAdamsConjecture
