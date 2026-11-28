module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.FundamentalGroupSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SphereBarRoute
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.EvenPicardUnitCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.PiOne
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.FundamentalGroupSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.FundamentalGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalenceCocone

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.RankOneFiberDegree StableAdams.RankOneFiberDegree.CoconeGluing
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option quotPrecheck false

open private RankOneFrame from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private frameVertex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
open private torusVertex unaryPoint sphereLeft chosenClosing forward winding_forward from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
open private originalRoute sphereBarRoute from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.FundamentalGroupSquare
open private originalDerived anchorPath markedKappa from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private trace_changePoint qTrace_unit from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
open private unaryAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private b from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "r" => RankOneFractureZero.rankOne
local notation "P" => placCorrectedRankOneUnaryIntervalTorusMap p q hpq
local notation "U" => placMarkedLocalizedRankOneToOriginalOrbitOmega p q
local notation "D" => placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq

variable (frame : RankOneFrame p q)

local notation "z" => frameVertex p q hpq frame
local notation "x" => torusVertex p q hpq frame
local notation "y" => unaryPoint p q hpq frame
local notation "C0" => chosenClosing p q hpq frame

private abbrev forwardOrdinary := loop (unaryAdams p q hpq) z C0

/-- The actual paper upper route and its right classifier read the signed
unit (q^w) at the chosen native frame. -/
theorem placCorrectedRankOneTorusOriginalOrbitSquare_winding_unit
    {label : GK (rankOneFactors (singularLocalTwoSphere p) RankOneFractureZero.rankOne)}
    (hg : IsPsiFrameLabel p q hpq label)
    (l : FundamentalGroup (Torus (unaryAdams p q hpq)) x) :
    placEvenPicardPointUnitEquiv p (originalRoute p q hpq x)
      (FundamentalGroup.map (originalRoute p q hpq) x l) =
      primeLocalUnit p q hpq ^
        (placCorrectedRankOneUnaryWinding p q hpq frame (FundamentalGroup.map P x l)).toAdd := by
  let f := originalRoute p q hpq
  let k := sphereBarRoute p q hpq
  let H := placCorrectedRankOneTorusOriginalOrbitSquare_homotopy p q hpq
  have h := trace_changePoint (evenPicardSpectrum p) (H.evalAt x) (FundamentalGroup.map f x l)
  rw [placCorrectedRankOneTorusOriginalOrbitSquare_onPiOne p q hpq x l] at h
  have hUnit :
      placEvenPicardPointUnitEquiv p (f x) (FundamentalGroup.map f x l) =
      placEvenPicardPointUnitEquiv p (k x) (FundamentalGroup.map k x l) :=
    (congrArg (fun t => Additive.toMul (placEvenStableQCoordEquiv p (Multiplicative.toAdd t))) h).symm
  rw [hUnit]
  let left := sphereLeft p q hpq
  let bottom := (SSet.toTop.map (placRankOneSphereBarMayToEvenPicard p)).hom
  change placEvenPicardPointUnitEquiv p (bottom (left (P x)))
      (FundamentalGroup.map ((bottom.comp left).comp P) x l) = _
  let a : FundamentalGroup _ y := FundamentalGroup.map P x l
  rw [FundamentalGroup.map_comp (bottom.comp left) P x]
  change placEvenPicardPointUnitEquiv p (bottom (left y))
    (FundamentalGroup.map (bottom.comp left) y a) = _
  rw [FundamentalGroup.map_comp bottom left y]
  exact (placRankOneSphereBarPiOneUnits_toEven p (left y)
    (FundamentalGroup.map left y a)).trans
    (placCorrectedRankOneUnaryLeft_winding_unit_viaGradeColimit p q hpq frame hg a)

/-- The directed physical forward loop reads as the frozen positive stable
generator through the actual original upper arrow. -/
theorem placCorrectedRankOneTorusToOriginalOrbitOmega_forwardTrace :
    Multiplicative.toAdd (placQZeroTrace (originalDerived p q) (U (D x))
      (FundamentalGroup.map ((U).comp D) x
        (FundamentalGroup.fromPath ⟦forwardOrdinary p q hpq frame⟧))) =
      homotopyOrbitPiOneGenerator p q hpq := by
  let d := placCorrectedRankOneUnaryToOriginalFibre p q hpq
  let hd := placCorrectedRankOneUnaryToOriginalFibre_adams p q hpq
  let j := ClosedMappingTorus.map (unaryAdams p q hpq) (b p q) d hd
  let V := (markedKappa p q).comp j
  let S : Spectrum.{1} := originalDerived p q
  let L := forwardOrdinary p q hpq frame
  have hU : (U).comp D = (realizedSpectrumMap S.qUnitHom).comp V := by
    apply ContinuousMap.ext
    intro t
    let I := placMarkedLocalizedRankOneTorusHomeo p q
    change realizedSpectrumMap S.qUnitHom (markedKappa p q (I (I.symm (j t)))) =
      realizedSpectrumMap S.qUnitHom (markedKappa p q (j t))
    rw [Homeomorph.apply_symm_apply]
  let e := mapClosingPath (unaryAdams p q hpq) (b p q) d hd z C0
  have hLoop : L.map j.continuous = loop (b p q) (d z) e :=
    map_loop (unaryAdams p q hpq) (b p q) d hd z C0
  have hTrace : stableTrace S (L.map V.continuous) =
      stableTrace S ((loop (b p q) (d z) e).map (markedKappa p q).continuous) := by
    apply stableTrace_ext
    intro t
    change markedKappa p q ((L.map j.continuous) t) = markedKappa p q ((loop (b p q) (d z) e) t)
    rw [hLoop]
  have hGenerator : stableTrace S (L.map V.continuous) = homotopyOrbitPiOneGenerator p q hpq :=
    hTrace.trans ((closed_closing_stableTrace_at p q hpq (d z) (anchorPath p q hpq (d z)) e).trans
      (homotopyOrbitPiOneGenerator_eq p q hpq).symm)
  change Multiplicative.toAdd (placQZeroTrace S (((U).comp D) x)
    (FundamentalGroup.map ((U).comp D) x (FundamentalGroup.fromPath ⟦L⟧))) = _
  rw [hU, FundamentalGroup.map_comp]
  change Multiplicative.toAdd (placQZeroTrace S _
    (FundamentalGroup.map (realizedSpectrumMap S.qUnitHom) (V x)
      (FundamentalGroup.map V x (FundamentalGroup.fromPath ⟦L⟧)))) = _
  rw [qTrace_unit]
  change Multiplicative.toAdd (traceHom S (V x)
    (FundamentalGroup.fromPath ⟦L.map V.continuous⟧)) = _
  rw [traceHom_loop]
  exact hGenerator

/-- The named stable classifier takes the frozen positive generator to
(q) through the whole original rank-one square. -/
theorem homotopyOrbitJ_positive_fromOriginalRankOneSquare :
    Additive.toMul (placEvenStableQCoordEquiv p
      (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) (homotopyOrbitPiOneGenerator p q hpq))) =
      primeLocalUnit p q hpq := by
  obtain ⟨g, hg⟩ := psiFrameLabel_exists p q hpq
  obtain ⟨f, _, _, _, _, _, _, _, _, _⟩ := psiFrameLabel_markedCocone p q hpq hg
  let fr := rfMarkedFrame Bpre X r f
  let x₀ := torusVertex p q hpq fr
  let L := forwardOrdinary p q hpq fr
  let l := FundamentalGroup.fromPath ⟦L⟧
  have h := placCorrectedRankOneTorusOriginalOrbitSquare_winding_unit p q hpq fr hg l
  change placEvenPicardPointUnitEquiv p _ (FundamentalGroup.map (originalRoute p q hpq) x₀ l) =
    primeLocalUnit p q hpq ^
      (placCorrectedRankOneUnaryWinding p q hpq fr (FundamentalGroup.fromPath ⟦forward p q hpq fr⟧)).toAdd at h
  rw [winding_forward] at h
  change _ = primeLocalUnit p q hpq ^ (1 : ℤ) at h
  rw [zpow_one] at h
  let raw := (U).comp D
  let right := placOriginalOrbitOmegaToEvenPicard p q hpq
  change placEvenPicardPointUnitEquiv p (right (raw x₀))
    (FundamentalGroup.map (right.comp raw) x₀ l) = _ at h
  rw [FundamentalGroup.map_comp right raw x₀] at h
  change placEvenPicardPointUnitEquiv p (right (raw x₀))
    (FundamentalGroup.map right (raw x₀) (FundamentalGroup.map raw x₀ l)) = _ at h
  rw [placOriginalOrbitOmegaToEvenPicard_onPiOne] at h
  have ht := congrArg
    (fun t => Additive.toMul (placEvenStableQCoordEquiv p
      (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) t)))
    (placCorrectedRankOneTorusToOriginalOrbitOmega_forwardTrace p q hpq fr)
  exact ht.symm.trans h

end StableAdams.PLocalStableAdamsConjecture
