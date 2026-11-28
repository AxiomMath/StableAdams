module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarRank
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.ClosingEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitJMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.CanonicalExtension
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.Conjugation
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.PowerBoundary
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma
open StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.MappingTorusLoopClass

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open OrbitIndex.Ray
open private integralGrade from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ClassifyingBarRank
open private group_iso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance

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
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA

local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "C" => GammaSpace.nabla (gammaCylinder (𝟙 Z) m)
local notation "A" => GammaSpace.nablaMap m
local notation "g" => integralGrade (originalRFZeroGradedGamma Bpre X hR)

/-- The named orbit identifies with the spectrification of the actual
corrected Γ interval pushout through the specified RF orbit comparison. -/
def placNamedOrbitToGammaCylinderIso :
    Ho.obj (homotopyOrbits (fractureAdamsOperation p q)) ≅ Ho.obj C :=
  jOrbitIsoConcrete p q hpq ≪≫ (endomorphismDerivedIso m Ho).symm

/-- The integer coordinate on stable π₁ of the actual Γ cylinder. -/
def placGammaCylinderPiOneEquiv : (C).stableHomotopyGroup 1 ≃+ ℤ :=
  let e := (placNamedOrbitToGammaCylinderIso p q hpq).symm
  letI := group_iso e 1
  (asIso (stableHomotopyGroupHoMap 1 e.hom)).addCommGroupIsoToAddEquiv.trans (kuOrbitRankEquivClosed p q hpq)

private theorem gammaPiOne_toCylinder (x : (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}).stableHomotopyGroup 1) :
    placGammaCylinderPiOneEquiv p q hpq (stableHomotopyGroupHoMap 1 (placNamedOrbitToGammaCylinderIso p q hpq).hom x) =
      kuOrbitRankEquivClosed p q hpq x :=
  congrArg (kuOrbitRankEquivClosed p q hpq)
    (stableHomotopyGroupHoMap_iso_inv_hom 1 (placNamedOrbitToGammaCylinderIso p q hpq).symm x)

/-- The exact marked generator is carried to the positive Γ interval class. -/
theorem placNamedOrbitToGammaCylinderIso_positive :
    stableHomotopyGroupHoMap 1 (placNamedOrbitToGammaCylinderIso p q hpq).hom (homotopyOrbitPiOneGenerator p q hpq) =
      (placGammaCylinderPiOneEquiv p q hpq).symm 1 := by
  apply (placGammaCylinderPiOneEquiv p q hpq).injective
  rw [gammaPiOne_toCylinder, kuOrbitRankEquivClosed_generator, AddEquiv.apply_symm_apply]

/-- Spectrification of the strict invariant Γ extension, followed by the May roof. -/
def placGammaCylinderJ : Ho.obj C ⟶ Ho.obj (evenPicardSpectrum p : Spectrum.{1}) :=
  Ho.map (GammaSpace.nablaMap (gammaInvariantExtension m j hj)) ≫ mayToEvenPicardHo p

theorem homotopyOrbitJ_fromGammaCylinder :
    homotopyOrbitJ p q hpq =
      (placNamedOrbitToGammaCylinderIso p q hpq).hom ≫ placGammaCylinderJ p q hpq := by
  let e := placNamedOrbitToGammaCylinderIso p q hpq
  let d := endomorphismDerivedIso m Ho
  let jIso := jOrbitIsoConcrete p q hpq
  have h : e.inv ≫ homotopyOrbitJ p q hpq = placGammaCylinderJ p q hpq :=
    (Category.assoc d.hom jIso.inv _).trans (homotopyOrbitJ_fromCorrectedGammaCylinder p q hpq)
  exact (e.hom_inv_id_assoc _).symm.trans (congrArg (e.hom ≫ ·) h)

end StableAdams.PLocalStableAdamsConjecture
