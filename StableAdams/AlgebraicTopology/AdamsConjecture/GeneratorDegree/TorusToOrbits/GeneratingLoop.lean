module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.GammaMappingCylinderZeroSpace
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.RealizedBaseComparison

@[expose] public section

/-!
# The forward rank-one loop in the realized corrected Γ orbit

The chosen Q zero space carries the actual closed forward interval from the
rank-one source in the proof of Theorem 5.11 of Kitchloo.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SequentialDerivedCoequalizer StableAdams.MappingTorusLoopClass StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

set_option autoImplicit false

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private RankOneFrame framePoint from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private qBasePoint from StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.GammaMappingCylinderZeroSpace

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
local notation "s" => GammaSpace.nablaMap m
local notation "b" => GammaSpace.nablaMap (gammaBase (𝟙 Z) m)
local notation "m₀" => ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((s).f 0))

private abbrev correctedBase (frame : RankOneFrame p q) : realizedZero C :=
  ClosedMappingTorus.realizedSpectrumMap b (framePoint p q hpq frame)

/-- The actual corrected rank-one basepoint of the realized Q zero space. -/
def placGammaCylinderOmegaRankOnePoint (frame : RankOneFrame p q) : realizedZero (C).qSpectrum :=
  replacementPoint C (correctedBase p q hpq frame)

/-- The ordinary fundamental group at the actual corrected rank-one base,
with forward winding oriented as in the stabilized cylinder. -/
def placGammaCylinderOmegaPiOneEquiv (frame : RankOneFrame p q) :
    FundamentalGroup (realizedZero (C).qSpectrum) (placGammaCylinderOmegaRankOnePoint p q hpq frame)
      ≃* Multiplicative ℤ :=
  (replacementTraceEquiv C (correctedBase p q hpq frame)).trans
    (placGammaCylinderPiOneEquiv p q hpq).toMultiplicative

private def spectrumForwardLoop (frame : RankOneFrame p q)
    (closing : Path (m₀ (framePoint p q hpq frame)) (framePoint p q hpq frame)) :
    Path (correctedBase p q hpq frame) (correctedBase p q hpq frame) := by
  let x := framePoint p q hpq frame
  let loop := ((ClosedMappingTorus.loop m₀ x closing).map
    (ClosedMappingTorus.spectrumCompare s).continuous).map
    (ClosedMappingTorus.realizedSpectrumMap (endomorphismComparison m)).continuous
  have h := (congrArg (ClosedMappingTorus.realizedSpectrumMap (endomorphismComparison m))
    (ClosedMappingTorus.spectrumCompare_vertex s x)).trans
    (endomorphismComparison_base_real m x)
  exact loop.cast h.symm h.symm

/-- The actual forward interval and chosen return, compared to the literal
Γ orbit and then mapped by its Q unit. -/
def placGammaCylinderOmegaForwardLoop (frame : RankOneFrame p q)
    (closing : Path (m₀ (framePoint p q hpq frame)) (framePoint p q hpq frame)) :
    Path (placGammaCylinderOmegaRankOnePoint p q hpq frame)
      (placGammaCylinderOmegaRankOnePoint p q hpq frame) :=
  (spectrumForwardLoop p q hpq frame closing).map (realMap (C).qUnitHom 0).f.continuous

/-- The comparison of the ordinary loop recovers its ordered stable class. -/
theorem placGammaCylinderOmegaForwardLoop_winding (frame : RankOneFrame p q)
    (closing : Path (m₀ (framePoint p q hpq frame)) (framePoint p q hpq frame)) :
    placGammaCylinderOmegaPiOneEquiv p q hpq frame
        (FundamentalGroup.fromPath ⟦placGammaCylinderOmegaForwardLoop p q hpq frame closing⟧) =
      Multiplicative.ofAdd (placGammaCylinderPiOneEquiv p q hpq
        (torusClass m (framePoint p q hpq frame) closing)) := by
  change (placGammaCylinderPiOneEquiv p q hpq).toMultiplicative
    (replacementTraceEquiv C (correctedBase p q hpq frame)
      (FundamentalGroup.fromPath
        ⟦(spectrumForwardLoop p q hpq frame closing).map (realMap (C).qUnitHom 0).f.continuous⟧)) = _
  rw [replacementTraceEquiv_map_loop]
  apply congrArg (fun t => Multiplicative.ofAdd (placGammaCylinderPiOneEquiv p q hpq t))
  change stableTrace C (spectrumForwardLoop p q hpq frame closing) =
    torusClass m (framePoint p q hpq frame) closing
  let loop := (ClosedMappingTorus.loop m₀ (framePoint p q hpq frame) closing).map
    (ClosedMappingTorus.spectrumCompare s).continuous
  refine (stableTrace_ext C (spectrumForwardLoop p q hpq frame closing) (loop.map
    (ClosedMappingTorus.realizedSpectrumMap (endomorphismComparison m)).continuous)
    (fun _ => rfl)).trans ?_
  exact (stableTrace_map (endomorphismComparison m) loop).symm

/-- The physical forward loop generates the ordinary fundamental group of
the chosen rank-one component, with coordinate 1. -/
theorem placGammaCylinderOmegaForwardLoop_positive (frame : RankOneFrame p q)
    (closing : Path (m₀ (framePoint p q hpq frame)) (framePoint p q hpq frame)) :
    placGammaCylinderOmegaPiOneEquiv p q hpq frame
        (FundamentalGroup.fromPath ⟦placGammaCylinderOmegaForwardLoop p q hpq frame closing⟧) =
      Multiplicative.ofAdd (1 : ℤ) := by
  rw [placGammaCylinderOmegaForwardLoop_winding,
    placGammaCylinder_positive_at_correctedRankOneVertex, AddEquiv.apply_symm_apply]

end StableAdams.PLocalStableAdamsConjecture
