module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.PiOne
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClass
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.RankOneComponent
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedStableGroupNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.ClosingLoopLift

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SequentialDerivedCoequalizer StableAdams.MappingTorusLoopClass StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private derivedCylinderGroupIso_inv from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup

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


local notation "r₁" => RankOneFractureZero.rankOne
local notation "f" => (RankOneFractureZero.adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).f
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "u" => uB (RF.obj Bpre).X.zeroGamma
local notation "hu" => uB_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "hv" => original_rf_zero_gamma_eval_adams Bpre a X hR hA
local notation "Rf" => rfPairHom p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Rc" => barPairHom p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) X hR hA

private abbrev closedTrace :=
  stableTrace (gammaCylinder (𝟙 _) f).nabla
    (originalClosingLoop p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
      (closedVertex p q hpq) (closedClosing p q hpq))

private theorem gammaCylinder_of_evaluationLift
    (x : (gammaCylinder (𝟙 Z) m).nabla.stableHomotopyGroup 1)
    (hx : stableHomotopyGroupMap (GammaSpace.nablaMap (cylMap m s v hv)) 1 x =
      stableHomotopyGroupMap (GammaSpace.nablaMap (cylMap f s u hu)) 1 (closedTrace p q hpq)) :
    stableHomotopyGroupHoMap 1 (placNamedOrbitToGammaCylinderIso p q hpq).hom (homotopyOrbitPiOneGenerator p q hpq) = x := by
  let e := jOrbitIsoConcrete p q hpq
  let d := endomorphismDerivedIso m Ho
  let yDer := endomorphismDerivedStableEquiv m 1 x
  let g := homotopyOrbitPiOneGenerator p q hpq
  let U := derivedFunctor.map Rf
  let V := derivedFunctor.map Rc
  have hRoof : e.hom ≫ Ho.map V = Ho.map U :=
    jOrbitIso_hom_bar p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) X hR hA
  have hUV : stableHomotopyGroupMap V 1 yDer = stableHomotopyGroupMap U 1 g := by
    have h₀ := endomorphismDerivedStableEquiv_natural f s u hu 1 (closedTrace p q hpq)
    have h₂ := endomorphismDerivedStableEquiv_natural m s v hv 1 x
    exact h₂.symm.trans ((congrArg (endomorphismDerivedStableEquiv s 1) hx).trans h₀)
  have hMap := congrArg (fun h => stableHomotopyGroupHoMap 1 h g) hRoof
  rw [stableHomotopyGroupHoMap_comp, ConcreteCategory.comp_apply,
    stableHomotopyGroupHoMap_ofSpectrumMap, stableHomotopyGroupHoMap_ofSpectrumMap] at hMap
  let : IsIso (stableHomotopyGroupMap V 1) :=
    barPairHom_weak p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) X hR hA 1
  have hClass : stableHomotopyGroupHoMap 1 e.hom g = yDer :=
    (ConcreteCategory.bijective_of_isIso (stableHomotopyGroupMap V 1)).1 (hMap.trans hUV.symm)
  change stableHomotopyGroupHoMap 1 (e.hom ≫ d.inv) g = x
  rw [stableHomotopyGroupHoMap_comp, ConcreteCategory.comp_apply, hClass, derivedCylinderGroupIso_inv]
  exact (endomorphismDerivedStableEquiv m 1).symm_apply_apply x

private abbrev RankOneFrame :=
  (rigidBar (RF.obj Bpre) X r₁ (zeroRS 1)).singNerve _⦋0⦌

private abbrev framePoint (frame : RankOneFrame p q) :=
  correctedVertexAtZero Z ⟨r₁, frame⟩

/-- The literal forward interval closed at any corrected rank-one vertex
represents the positive class of the actual Γ pushout. -/
theorem placGammaCylinder_positive_at_correctedRankOneVertex
    (frame : RankOneFrame p q) (closing : Path
      (ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((GammaSpace.nablaMap m).f 0))
        (framePoint p q hpq frame)) (framePoint p q hpq frame)) :
    torusClass m (framePoint p q hpq frame) closing = (placGammaCylinderPiOneEquiv p q hpq).symm 1 := by
  have hLift := rfZeroRigidBarGammaEval_hlift_at_markedFrame p q hpq _
    (correctedRankOneVertex_eval_joined p q hpq frame) closing
  exact (gammaCylinder_of_evaluationLift p q hpq _ hLift).symm.trans
    (placNamedOrbitToGammaCylinderIso_positive p q hpq)

end StableAdams.PLocalStableAdamsConjecture
