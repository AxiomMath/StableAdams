module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.PiOne
import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsInvariantGrade
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance
public import StableAdams.AlgebraicTopology.Picard.Even.PiZero
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsOrbits
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.Conjugation

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer StableAdams.EvenPicardSpectrum
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.BFGamma StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private integralGrade integralGrade_natural correctedIntegralGrade_invariant from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.AdamsInvariantGrade
open private group_iso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.IsoInvariance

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
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA

local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "C" => GammaSpace.nabla (gammaCylinder (𝟙 Z) m)
local notation "g" => integralGrade (originalRFZeroGradedGamma Bpre X hR)

/-- Signed components of the actual Γ cylinder are indexed integrally. -/
def placGammaCylinderPiZeroRankEquiv : (C).stableHomotopyGroup 0 ≃+ ℤ :=
  let e := (placNamedOrbitToGammaCylinderIso p q hpq).symm
  letI := group_iso e 0
  (asIso (stableHomotopyGroupHoMap 0 e.hom)).addCommGroupIsoToAddEquiv.trans (placKuOrbitZeroRank p q hpq)

theorem placGammaCylinderJ_intrinsicRank (x : (C).stableHomotopyGroup 0) :
    evenStableIntegerRank p (stableHomotopyGroupHoMap 0 (placGammaCylinderJ p q hpq) x) =
      placGammaCylinderPiZeroRankEquiv p q hpq x := by
  let e := placNamedOrbitToGammaCylinderIso p q hpq
  let J := placGammaCylinderJ p q hpq
  let y := stableHomotopyGroupHoMap 0 e.inv x
  have h := ConcreteCategory.congr_hom (stableHomotopyGroupHoMap_comp 0 e.hom J) y
  rw [← homotopyOrbitJ_fromGammaCylinder p q hpq] at h
  change stableHomotopyGroupHoMap 0 (homotopyOrbitJ p q hpq) y =
    stableHomotopyGroupHoMap 0 J (stableHomotopyGroupHoMap 0 e.hom (stableHomotopyGroupHoMap 0 e.inv x)) at h
  rw [stableHomotopyGroupHoMap_iso_inv_hom 0 e x] at h
  exact (congrArg (evenStableIntegerRank p) h).symm.trans (homotopyOrbitJ_intrinsicRank p q hpq y)

end StableAdams.PLocalStableAdamsConjecture
