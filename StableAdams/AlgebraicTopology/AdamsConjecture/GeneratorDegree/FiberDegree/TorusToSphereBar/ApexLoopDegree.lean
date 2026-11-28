module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PrimeUnit
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.StableFundamentalGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.RankOneComponent
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.InvariantLoopClass
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ApexLoopPicardProjection
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.ApexLoop
import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.LoopLift
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.StableTrace
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalenceDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalenceCocone
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.RankOneFiberDegree StableAdams.RankOneFiberDegree.CoconeGluing StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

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

local notation "r₁" => RankOneFractureZero.rankOne
local notation "extension" => GammaSpace.nablaMap (gammaInvariantExtension m j hj)
local notation "positive" => AddEquiv.symm (placGammaCylinderPiOneEquiv p q hpq) 1

private theorem gammaCylinder_sameFrame_leftTrace {g : GK (rankOneFactors X r₁)}
    (hg : IsPsiFrameLabel p q hpq g) :
    stableHomotopyGroupMap extension 1 positive =
      stableTrace (mayZeroSectionSpectrum p) ((originalMayF4ApexLoop p r₁ g).map
        (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) := by
  obtain ⟨frame, track, correction, diagram, start, transport, corr, edge, mark, terminal⟩ :=
    psiFrameLabel_markedCocone p q hpq hg
  have start' := start.trans (rfMarkedFrame_postPE_eq_postP Bpre a X hR hA r₁
    (actualRankOneRigidHyp p q hpq) (actualAdams_fibφ_weak p q hpq) frame).symm
  obtain ⟨closing, closingEq⟩ :=
    originalMayF4ApexLoop_actual_closing p q hpq diagram track frame transport start' mark
  let w := rfMarkedFrame Bpre X r₁ frame
  let x := correctedVertexAtZero Z ⟨r₁, w⟩
  have hPositive : torusClass m x closing = positive :=
    placGammaCylinder_positive_at_correctedRankOneVertex p q hpq w closing
  have hApex := originalMayF4ApexLoop_hz_actual p q hpq diagram track _ frame transport corr start' mark
    g frame edge terminal closing closingEq
  exact (congrArg (stableHomotopyGroupMap extension 1) hPositive.symm).trans
    ((gammaInvariantExtension_stableTrace m j hj x closing).trans hApex.symm)

/-- The native projected sphere loop of the marked Adams frame has degree q. -/
theorem placNativeAdamsFrame_apex_degree {g : GK (rankOneFactors X r₁)}
    (hg : IsPsiFrameLabel p q hpq g) :
    Additive.toMul (placEvenStableQCoordEquiv p
      (stableTrace (evenPicardSpectrum p) ((originalMayF4ApexLoop p r₁ g).map
        (realMap (rectifiedMayToEvenPicard p) 0).f.continuous))) = primeLocalUnit p q hpq := by
  obtain ⟨D, z, ell, j₀, hclass, e, he₀, he₁, nativeLoop, hσ, right⟩ :=
    FoldToUnitLoopTrace.originalMayF4ApexLoop_hproj p r₁ g rfl (mayUnitVertex p) (unit_mayUnitVertex p)
  obtain ⟨evenPoint, pointEq, evenLoop, projectedEq⟩ := mayUnitVertex_evenLift p nativeLoop
  have hTrace := htrace_of_projected evenPoint pointEq evenLoop nativeLoop projectedEq _ right
  have hDegree := psiFrameLabel_hdeg p q hpq hg (mayUnitVertex p) (unit_mayUnitVertex p)
    D z ell j₀ hclass e he₀ he₁ nativeLoop hσ
  rw [placEvenStableQCoordEquiv_apply, hTrace,
    picardPiOneUnitCoordinate_positive evenPoint (unit_mayUnitVertex p) pointEq evenLoop nativeLoop
      projectedEq]
  exact (targetQReadout_eq_primeLocalUnit_iff evenPoint (unit_mayUnitVertex p) pointEq evenLoop nativeLoop
    projectedEq q hpq).2 hDegree

end StableAdams.PLocalStableAdamsConjecture
