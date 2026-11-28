module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarFiberSimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.SelfEquivalenceZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusHomeomorph

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open TauCeti StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open private RankOneFrame framePoint from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private frameImage from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.SelfEquivalenceZeroSpace
open private unaryAdams unaryVertex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private frameVertex includedClosing forward_basepoint gammaOmegaReal from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
variable (frame : RankOneFrame p q)

private abbrev torusVertex := StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus.vertex
  (unaryAdams p q hpq) (frameVertex p q hpq frame)

private abbrev unaryPoint := unaryVertex p q hpq (frameVertex p q hpq frame)

private abbrev homeo := placCorrectedRankOneUnaryIntervalTorusHomeo p q hpq

private theorem homeo_mark : homeo p q hpq (torusVertex p q hpq frame) = unaryPoint p q hpq frame :=
  (placCorrectedRankOneUnaryIntervalTorusHomeo_map p q hpq _).trans
    (placCorrectedRankOneUnaryIntervalTorusMap_vertex p q hpq _)

private def unaryFundamentalEquiv :=
  FundamentalGroup.homeomorphMulEquivOfEq (homeo p q hpq) (homeo_mark p q hpq frame)

/-- The winding coordinate of the actual corrected unary rank-one interval pushout. -/
def placCorrectedRankOneUnaryWinding :
    FundamentalGroup _ (unaryPoint p q hpq frame) ≃* Multiplicative ℤ :=
  (unaryFundamentalEquiv p q hpq frame).symm.trans
    (@windingEquiv _ _ (unaryAdams p q hpq) (placCorrectedRankOneUnaryFibre_simplyConnected p q hpq)
      (frameVertex p q hpq frame))

private abbrev chosenClosing := placCorrectedRankOneUnaryClosing p q hpq (frameVertex p q hpq frame)

private abbrev forward := placCorrectedRankOneUnaryForwardLoop p q hpq
  (frameVertex p q hpq frame) (chosenClosing p q hpq frame)

private theorem winding_forward :
    placCorrectedRankOneUnaryWinding p q hpq frame (FundamentalGroup.fromPath ⟦forward p q hpq frame⟧) =
      Multiplicative.ofAdd 1 := by
  let L := loop (unaryAdams p q hpq) (frameVertex p q hpq frame) (chosenClosing p q hpq frame)
  let a := unaryFundamentalEquiv p q hpq frame
  have h : a (FundamentalGroup.fromPath ⟦L⟧) = FundamentalGroup.fromPath ⟦forward p q hpq frame⟧ := by
    unfold a unaryFundamentalEquiv
    rw [FundamentalGroup.homeomorphMulEquivOfEq_apply, _root_.FundamentalGroup.mapOfEq_apply]
    apply congrArg (fun x => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk x))
    apply Path.ext
    funext t
    exact placCorrectedRankOneUnaryIntervalTorusHomeo_map p q hpq (L t)
  rw [← h]
  change @windingEquiv _ _ (unaryAdams p q hpq) (placCorrectedRankOneUnaryFibre_simplyConnected p q hpq)
    (frameVertex p q hpq frame) (a.symm (a (FundamentalGroup.fromPath ⟦L⟧))) = _
  rw [MulEquiv.symm_apply_apply]
  exact @windingEquiv_loop _ _ (unaryAdams p q hpq) (placCorrectedRankOneUnaryFibre_simplyConnected p q hpq)
    (frameVertex p q hpq frame) (chosenClosing p q hpq frame)

private abbrev upperGroup :=
  _root_.FundamentalGroup.mapOfEq (gammaOmegaReal p q hpq) (forward_basepoint p q hpq frame)

private abbrev sphereLeft := (SSet.toTop.map (placCorrectedRankOneUnaryToSphereBar p q hpq)).hom
private abbrev sphereMay := (SSet.toTop.map (placRankOneSphereBarToLiteralOmegaSimplicial p)).hom

/-- The actual left forward class, read in the ordered stable coordinate of the literal May space. -/
def placCorrectedRankOneUnaryLeftForward_trace : (mayZeroSectionSpectrum p).stableHomotopyGroup 1 :=
  let L := sphereLeft p q hpq
  let B := sphereMay p
  let x := unaryPoint p q hpq frame
  Multiplicative.toAdd (placQZeroTrace (mayZeroSectionSpectrum p) (B (L x))
    (_root_.FundamentalGroup.map B (L x)
      (_root_.FundamentalGroup.map L x (_root_.FundamentalGroup.fromPath ⟦forward p q hpq frame⟧))))

private theorem leftForwardTrace_eq :
    placCorrectedRankOneUnaryLeftForward_trace p q hpq frame =
      Multiplicative.toAdd (replacementTraceEquiv (mayZeroSectionSpectrum p) (frameImage p q hpq frame)
        (placGammaCylinderOmegaToLiteralMay_onPiOne p q hpq frame
          (_root_.FundamentalGroup.fromPath ⟦placGammaCylinderOmegaForwardLoop p q hpq frame
            (includedClosing p q hpq frame (chosenClosing p q hpq frame))⟧))) := by
  let x := unaryPoint p q hpq frame
  let r := placGammaCylinderOmegaToLiteralMay p q hpq
  let F := (sphereMay p).comp (sphereLeft p q hpq)
  let s := forward p q hpq frame
  let c := chosenClosing p q hpq frame
  let t := placGammaCylinderOmegaForwardLoop p q hpq frame (includedClosing p q hpq frame c)
  let T := mayZeroSectionSpectrum p
  have hs : ∀ u, s.map F.continuous u = t.map r.continuous u := by
    intro u
    change F (s u) = r (t u)
    have h₁ := ContinuousMap.congr_fun (placCorrectedRankOneUnaryLiteralSphereSquare_realized p q hpq) (s u)
    have h₂ := congrArg (fun a => a u) (placCorrectedRankOneUnaryForwardLoop_toGamma p q hpq frame c)
    exact h₁.symm.trans (congrArg r h₂)
  have ht : stableTrace T.qSpectrum (s.map F.continuous) = stableTrace T.qSpectrum (t.map r.continuous) :=
    stableTrace_ext T.qSpectrum _ _ hs
  rw [placGammaCylinderOmegaToLiteralMay_onPiOne_eq_mapOfEq]
  let j : r (placGammaCylinderOmegaRankOnePoint p q hpq frame) =
      replacementPoint T (frameImage p q hpq frame) := replacementPoint_naturality _ _
  let units := fun l => Multiplicative.toAdd (replacementTraceEquiv T (frameImage p q hpq frame) l)
  have hm := _root_.FundamentalGroup.mapOfEq_apply r j (_root_.FundamentalGroup.fromPath ⟦t⟧)
  change _ = units (_root_.FundamentalGroup.mapOfEq r j (_root_.FundamentalGroup.fromPath ⟦t⟧))
  refine Eq.trans ?_ (congrArg units hm).symm
  change (replacementStableEquiv T).symm (Multiplicative.toAdd (traceHom T.qSpectrum (F x)
      (_root_.FundamentalGroup.fromPath ⟦s.map F.continuous⟧))) =
    (replacementStableEquiv T).symm (Multiplicative.toAdd (traceHom T.qSpectrum _
      (_root_.FundamentalGroup.fromPath ⟦(t.map r.continuous).cast j.symm j.symm⟧)))
  rw [traceHom_loop, traceHom_loop]
  exact congrArg (replacementStableEquiv T).symm
    (ht.trans (stableTrace_ext T.qSpectrum (t.map r.continuous)
      ((t.map r.continuous).cast j.symm j.symm) (fun _ => rfl)))

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA
local notation "classifier" => GammaSpace.nablaMap (gammaInvariantExtension m j hj)

/-- The actual unary left image is the strict Γ classifier of the positive stable class. -/
theorem placCorrectedRankOneUnaryLeftForward_stable :
    placCorrectedRankOneUnaryLeftForward_trace p q hpq frame =
      stableHomotopyGroupMap classifier 1 ((placGammaCylinderPiOneEquiv p q hpq).symm 1) :=
  (leftForwardTrace_eq p q hpq frame).trans
    (placGammaCylinderOmegaToLiteralMay_forward_stable p q hpq frame
      (includedClosing p q hpq frame (chosenClosing p q hpq frame)))

end StableAdams.PLocalStableAdamsConjecture
