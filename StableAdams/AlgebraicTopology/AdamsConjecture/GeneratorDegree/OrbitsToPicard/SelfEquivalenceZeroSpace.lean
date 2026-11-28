module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.GeneratingLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.GeneratingLoop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacementImagePoint
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacementNaturality

@[expose] public section

/-!
# The strict corrected Γ classifier on the realized Q zero spaces

This realizes the corrected invariant extension into the literal May model
and computes its image on the ordinary fundamental group using the geometric
frame degree in the proof of Theorem 5.11 of Kitchloo.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedFibrationClassification.CBar StableAdams.MappingTorusLoopClass StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.RankOneFiberDegree
open StableAdams.ConnectiveComplexKTheory.Principalization

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private RankOneFrame framePoint from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private correctedBase from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.GeneratingLoop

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
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA
local notation "C" => GammaSpace.nabla (gammaCylinder (𝟙 Z) m)
local notation "T" => mayZeroSectionSpectrum p
local notation "F" => GammaSpace.nablaMap (gammaInvariantExtension m j hj)
local notation "m₀" => ClosedMappingTorus.realizedEnd
  (PtSSet.toSSet.map ((GammaSpace.nablaMap m).f 0))

/-- The actual realization of the strict invariant Γ extension after Q. -/
def placGammaCylinderOmegaToLiteralMay :
    C(realizedZero (C).qSpectrum, realizedZero (T).qSpectrum) :=
  (realMap (qMapHom F) 0).f

private abbrev frameImage (frame : RankOneFrame p q) : realizedZero T :=
  (realMap F 0).f (correctedBase p q hpq frame)

/-- The actual group map at the image of the original corrected rank-one base. -/
def placGammaCylinderOmegaToLiteralMay_onPiOne (frame : RankOneFrame p q) :
    FundamentalGroup (realizedZero (C).qSpectrum) (placGammaCylinderOmegaRankOnePoint p q hpq frame) →*
      FundamentalGroup (realizedZero (T).qSpectrum) (replacementPoint T (frameImage p q hpq frame)) :=
  replacementGroupMapOfEq F (correctedBase p q hpq frame) rfl

/-- The actual induced homomorphism has the ordinary-image endpoint equality
from the Q unit's strict naturality. -/
theorem placGammaCylinderOmegaToLiteralMay_onPiOne_eq_mapOfEq (frame : RankOneFrame p q) :
    placGammaCylinderOmegaToLiteralMay_onPiOne p q hpq frame =
      FundamentalGroup.mapOfEq (placGammaCylinderOmegaToLiteralMay p q hpq)
        (replacementPoint_naturality F (correctedBase p q hpq frame)) := by
  rfl

/-- The actual zero-space group map carries the ordinary forward loop to
the stable image of the positive corrected winding. -/
theorem placGammaCylinderOmegaToLiteralMay_forward_stable (frame : RankOneFrame p q)
    (closing : Path (m₀ (framePoint p q hpq frame)) (framePoint p q hpq frame)) :
    Multiplicative.toAdd (replacementTraceEquiv T (frameImage p q hpq frame)
      (placGammaCylinderOmegaToLiteralMay_onPiOne p q hpq frame
        (FundamentalGroup.fromPath ⟦placGammaCylinderOmegaForwardLoop p q hpq frame closing⟧))) =
      stableHomotopyGroupMap F 1 ((placGammaCylinderPiOneEquiv p q hpq).symm 1) := by
  let α := FundamentalGroup.fromPath ⟦placGammaCylinderOmegaForwardLoop p q hpq frame closing⟧
  change Multiplicative.toAdd (replacementTraceEquiv T (frameImage p q hpq frame)
    (replacementGroupMapOfEq F (correctedBase p q hpq frame) rfl α)) = _
  rw [replacementTraceEquiv_naturalityOfEq]
  apply congrArg (stableHomotopyGroupMap F 1)
  apply (placGammaCylinderPiOneEquiv p q hpq).injective
  rw [AddEquiv.apply_symm_apply]
  exact congrArg Multiplicative.toAdd
    (placGammaCylinderOmegaForwardLoop_positive p q hpq frame closing)

end StableAdams.PLocalStableAdamsConjecture
