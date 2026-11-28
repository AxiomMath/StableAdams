module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.AdamsOperation
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtensionLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PicardComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.Equivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.ClosingLoopHomotopy
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.LeftLoopEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.Naturality

@[expose] public section

/-!
# The apex comparison at the glued frame return

Reference: Kitchloo, Theorem 5.11.

The apex comparison `hz` of the left leg at the actual glued frame return: the closing path is the
realized pasted return in the zero space of the corrected-bar Γ-space, and its May classification is
homotopic to the realized frame loop of the label.
-/

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedSmashFibration.Fibrewise
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.PrincipalizationPushforward
open StableAdams.RankOneFiberDegree StableAdams.PLocalStableAdamsConjecture StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.RankOneFiberDegree.CoconeGluing

open private Frames in StableAdams.RankOneFiberDegree.rankOneF3_moving_frame
open private B c in StableAdams.RankOneFiberDegree.frame_relative_forward
open private transportIn correctionIn edgeIn movingLeg in descend_frame_path_edge
open private markIn from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone
open private markedPoint directedPath transportEdge from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.PastedEdgePath

/-- The forward interval coordinate of the directed simplex path is the segment `0 → 1`. -/
theorem segP_zero_one_eq (time : I) :
    (segP (n := 1) 0 1 time : stdSimplex ℝ (Fin 2)) = stdSimplexHomeomorphUnitInterval.symm time := by
  apply stdSimplexHomeomorphUnitInterval.injective
  rw [Homeomorph.apply_symm_apply]
  exact StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath.coord1_segP time

/-- The directed path of a represented edge is pointwise the realized edge of its simplex. -/
theorem directedPath_eq_realizedEdge {T : SSet.{1}} (edge : (Δ[1] : SSet.{1}) ⟶ T)
    {a b : T _⦋0⦌} (l : T.Edge a b) (edgeEq : SSet.yonedaEquiv edge = l.edge) (time : I) :
    directedPath edge time = realizedEdge l time := by
  change simplex (SSet.yonedaEquiv edge) (stdSimplexHomeomorphUnitInterval.symm time) =
    simplex l.edge (segP 0 1 time)
  rw [edgeEq, segP_zero_one_eq]

/-- A realized return homotopic to the directed path of a loop edge, recast as a loop at the
vertex of that edge. -/
theorem f4_realized_return_loop {T : SSet.{1}} (cocone : pathEdgeShape ⟶ T) {v : T _⦋0⦌}
    (l : T.Edge v v) (terminal : SSet.yonedaEquiv (edgeIn ≫ cocone) = l.edge)
    (start : markedPoint ((SSet.stdSimplex.δ 1 ≫ transportEdge) ≫ cocone) =
      markedPoint (SSet.stdSimplex.δ 1 ≫ (edgeIn ≫ cocone)))
    (finish : markedPoint ((SSet.stdSimplex.δ 0 ≫ edgeIn) ≫ cocone) =
      markedPoint (SSet.stdSimplex.δ 0 ≫ (edgeIn ≫ cocone)))
    (homotopic : (f4_realized_return cocone).Homotopic
      ((directedPath (edgeIn ≫ cocone)).cast start finish)) :
    ∃ w r : Path (vertex v) (vertex v), (∀ time, w time = f4_realized_return cocone time) ∧
      w.Homotopic r ∧ ∀ time, r time = realizedEdge l time := by
  have source : markedPoint (SSet.stdSimplex.δ 1 ≫ (edgeIn ≫ cocone)) = vertex v := by
    simp only [markedPoint, SSet.stdSimplex.yonedaEquiv_δ_comp]
    rw [terminal]
    exact congrArg vertex l.src_eq
  have target : markedPoint (SSet.stdSimplex.δ 0 ≫ (edgeIn ≫ cocone)) = vertex v := by
    simp only [markedPoint, SSet.stdSimplex.yonedaEquiv_δ_comp]
    rw [terminal]
    exact congrArg vertex l.tgt_eq
  exact ⟨(f4_realized_return cocone).cast (source.symm.trans start.symm) (target.symm.trans finish.symm),
    (directedPath (edgeIn ≫ cocone)).cast source.symm target.symm, fun _ => rfl,
    homotopic.pathCast (source.symm.trans start.symm) (target.symm.trans finish.symm),
    fun time => directedPath_eq_realizedEdge (edgeIn ≫ cocone) l terminal time⟩

private abbrev U := PtSSet.toSSet.{1}

variable (p : ℕ) [Fact p.Prime]

private abbrev X := singularLocalTwoSphere p

section Generic

variable (base : RigSObj.{1}) (sectioned : IsSectioned (X p) (RF.obj base)) (grade : Vec 1)

local notation "row" => rfZeroRigidBarGamma base (X p) sectioned
local notation "classifierΓ" => rfZeroRigidBarMayClassifier base (X p) sectioned
local notation "incl" => rfZeroRigidBarGradeInclusion base (X p) sectioned grade
local notation "toZero" => incl ≫ U.map ((row).nablaZeroIso.inv)

set_option maxHeartbeats 800000 in
/-- The apex comparison `hz` for any endomorphism `m` under which the May classifier is invariant,
at a glued frame return whose realized pasted return in the zero space is the closing path. -/
theorem originalMayF4ApexLoop_hz_gluedReturn_of_invariant
    (m : (row) ⟶ (row))
    (hj : GammaSpace.nablaMap m ≫ GammaSpace.nablaMap (classifierΓ) = GammaSpace.nablaMap (classifierΓ))
    (diagram : pathEdgeShape ⟶ (B base (X p) grade).singNerve)
    (transport correction : C(ULift.{1} I, Frames base (X p) grade))
    (transportEq : transportIn ≫ diagram = movingLeg base (X p) grade transport)
    (correctionEq : correctionIn ≫ diagram = movingLeg base (X p) grade correction)
    (label : GK (rankOneFactors (X p) grade)) (edgeFrame : Frames base (X p) grade)
    (edgeEq : edgeIn ≫ diagram =
      SSet.yonedaEquiv.symm (correctedFrameSimplex base (X p) grade label edgeFrame))
    (frameEq : (frameJ base (X p) grade (zeroRS 1)).app (op ⦋1⦌)
      (correctedFrameSimplex base (X p) grade label edgeFrame) = forwardFrameSimplex (X p) grade label)
    (x : realizedZero ((row).nabla : Spectrum.{1}))
    (closing : Path (ClosedMappingTorus.realizedEnd (U.map ((GammaSpace.nablaMap m).f 0)) x) x)
    (closingEq : ∀ time, closing time = f4_realized_return (diagram ≫ toZero) time) :
    stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p grade label).map
          (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
      stableTrace (mayZeroSectionSpectrum p)
        (ClosedMappingTorus.invariantClosingLoop (GammaSpace.nablaMap m)
          (GammaSpace.nablaMap (classifierΓ)) hj x closing) := by
  obtain ⟨terminal, start, finish, homotopic⟩ := rfMayClassifier_gluedReturn_terminal base (X p)
    sectioned grade diagram transport correction transportEq correctionEq label edgeFrame edgeEq frameEq
  let classifier := U.map ((classifierΓ).hom.app (FinPt.of 1))
  let classified := diagram ≫ incl ≫ classifier
  let loopEdge := mayF4OriginalLoopEdge p grade label
  let kL := U.map (StableAdams.EvenPicardSpectrum.mayZeroSectionGamma (X p)).nablaZeroIso.inv
  let J := U.map ((GammaSpace.nablaMap (classifierΓ)).f 0)
  obtain ⟨w, r, wEq, wr, rEq⟩ := f4_realized_return_loop classified loopEdge terminal start finish
    homotopic
  have square : (diagram ≫ toZero) ≫ J = classified ≫ kL := by
    have nat := congrArg (fun morphism => U.map morphism)
      (StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification.nablaZeroIso_inv_naturality (classifierΓ))
    simp only [Functor.map_comp] at nat
    simp only [classified, Category.assoc]
    exact congrArg (fun tail => diagram ≫ incl ≫ tail) nat
  refine originalMayF4ApexLoop_hz_of_homotopic p grade label (GammaSpace.nablaMap m)
    (GammaSpace.nablaMap (classifierΓ)) hj x closing w r ?_ wr loopEdge rfl rEq
  intro time
  exact (congrArg (SSet.toTop.map J).hom (closingEq time)).trans
    ((f4_realized_return_map (diagram ≫ toZero) J time).trans
      ((congrArg (fun cocone => (f4_realized_return cocone) time) square).trans
        ((f4_realized_return_map classified kL time).symm.trans
          (congrArg (SSet.toTop.map kL).hom (wEq time)).symm)))

variable (adams : base ⟶ base) (adamsEquiv : RigSObj.IsEquiv (RF.map adams))

local notation "action" => rfZeroRigidBarGammaAdams base adams (X p) sectioned adamsEquiv
local notation "sectionedRow" => (⟨RF.obj base, sectioned⟩ : Sectioned (X p))
local notation "sectionedAction" =>
  StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence (A := sectionedRow) (B := sectionedRow)
    (RF.map adams) adamsEquiv

set_option maxHeartbeats 800000 in
/-- The apex comparison `hz` at the actual twisted frame return of the Adams action: the twisted
return exists, and every closing path that is pointwise the realized pasted return satisfies `hz`. -/
theorem originalMayF4ApexLoop_hz_actualReturn
    (diagram : pathEdgeShape ⟶ (B base (X p) grade).singNerve)
    (track : C(I, Frames base (X p) grade)) (correction : C(ULift.{1} I, Frames base (X p) grade))
    (frame : Frames base (X p) grade)
    (transportEq : transportIn ≫ diagram =
      movingLeg base (X p) grade (track.comp ⟨ULift.down, continuous_uliftDown⟩))
    (correctionEq : correctionIn ≫ diagram = movingLeg base (X p) grade correction)
    (startFrame : track 0 = postPE sectionedAction 1 grade frame)
    (finishFrame : markIn ≫ diagram =
      SSet.yonedaEquiv.symm (rfMarkedFrame base (X p) grade frame))
    (label : GK (rankOneFactors (X p) grade)) (edgeFrame : Frames base (X p) grade)
    (edgeEq : edgeIn ≫ diagram =
      SSet.yonedaEquiv.symm (correctedFrameSimplex base (X p) grade label edgeFrame))
    (frameEq : (frameJ base (X p) grade (zeroRS 1)).app (op ⦋1⦌)
      (correctedFrameSimplex base (X p) grade label edgeFrame) = forwardFrameSimplex (X p) grade label) :
    let mark := (toZero).app (op ⦋0⦌) (rfMarkedFrame base (X p) grade frame)
    let atZero := U.map ((GammaSpace.nablaMap (action)).f 0)
    (∃ closing : Path (SSet.toTop.map atZero (vertex mark)) (vertex mark),
      ∀ time, closing time = f4_realized_return (diagram ≫ toZero) time) ∧
    ∀ closing : Path (SSet.toTop.map atZero (vertex mark)) (vertex mark),
      (∀ time, closing time = f4_realized_return (diagram ≫ toZero) time) →
      stableTrace (mayZeroSectionSpectrum p)
          ((originalMayF4ApexLoop p grade label).map
            (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
        stableTrace (mayZeroSectionSpectrum p)
          (ClosedMappingTorus.invariantClosingLoop (GammaSpace.nablaMap (action))
            (GammaSpace.nablaMap (classifierΓ))
            (nabla_invariant (action) (classifierΓ)
              (original_rf_may_classifier_adams base adams (X p) sectioned adamsEquiv))
            (vertex mark) closing) := by
  intro mark atZero
  exact ⟨f4_actual_twisted_return base adams (X p) sectioned adamsEquiv grade diagram track frame
      transportEq startFrame finishFrame,
    fun closing closingEq => originalMayF4ApexLoop_hz_gluedReturn_of_invariant p base sectioned grade
      (action) _ diagram _ correction transportEq correctionEq label edgeFrame edgeEq frameEq
      (vertex mark) closing closingEq⟩

end Generic

section Actual

open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

variable (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "rankOne" => RankOneFractureZero.rankOne
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "m" => rfZeroRigidBarGammaAdams Bpre a (X p) hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre (X p) hR
local notation "hj" => original_rf_may_classifier_adams Bpre a (X p) hR hA
local notation "sing" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "ev" => rfZeroRigidBarGammaEval Bpre (X p) hR
local notation "rowA" => rfZeroRigidBarGamma Bpre (X p) hR
local notation "markedVertex" frame => vertex ((PtSSet.toSSet.map ((rowA).nablaZeroIso.inv)).app (op ⦋0⦌)
  ((rfZeroRigidBarGradeInclusion Bpre (X p) hR rankOne).app (op ⦋0⦌)
    (rfMarkedFrame Bpre (X p) rankOne frame)))
local notation "toZeroA" => rfZeroRigidBarGradeInclusion Bpre (X p) hR rankOne ≫
  PtSSet.toSSet.map ((rowA).nablaZeroIso.inv)

set_option maxHeartbeats 800000 in
/-- The apex comparison `hz` for the actual marked rank-one data of `(p, q)`, at the corrected
vertex of the marked frame and any closing path that is pointwise the realized glued return. -/
theorem originalMayF4ApexLoop_hz_actual
    (diagram : pathEdgeShape ⟶ (B Bpre (X p) rankOne).singNerve)
    (track : C(I, Frames Bpre (X p) rankOne))
    (correction : C(ULift.{1} I, Frames Bpre (X p) rankOne))
    (frame : Frames Bpre (X p) rankOne)
    (transportEq : transportIn ≫ diagram =
      movingLeg Bpre (X p) rankOne (track.comp ⟨ULift.down, continuous_uliftDown⟩))
    (correctionEq : correctionIn ≫ diagram = movingLeg Bpre (X p) rankOne correction)
    (startFrame : track 0 = postPE (StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence
      (A := (⟨RF.obj Bpre, hR⟩ : Sectioned (X p))) (B := (⟨RF.obj Bpre, hR⟩ : Sectioned (X p)))
      (RF.map a) hA) 1 rankOne frame)
    (finishFrame : markIn ≫ diagram =
      SSet.yonedaEquiv.symm (rfMarkedFrame Bpre (X p) rankOne frame))
    (g : GK (rankOneFactors (X p) rankOne)) (edgeFrame : Frames Bpre (X p) rankOne)
    (edgeEq : edgeIn ≫ diagram =
      SSet.yonedaEquiv.symm (correctedFrameSimplex Bpre (X p) rankOne g edgeFrame))
    (frameEq : (frameJ Bpre (X p) rankOne (zeroRS 1)).app (op ⦋1⦌)
      (correctedFrameSimplex Bpre (X p) rankOne g edgeFrame) = forwardFrameSimplex (X p) rankOne g)
    (closing : Path (ClosedMappingTorus.realizedEnd
      (PtSSet.toSSet.map ((GammaSpace.nablaMap m).f 0)) (markedVertex frame)) (markedVertex frame))
    (closingEq : ∀ time, closing time = f4_realized_return (diagram ≫ toZeroA) time) :
    stableTrace (mayZeroSectionSpectrum p)
        ((originalMayF4ApexLoop p rankOne g).map
          (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous) =
      stableTrace (mayZeroSectionSpectrum p)
        (ClosedMappingTorus.invariantClosingLoop (GammaSpace.nablaMap m) (GammaSpace.nablaMap j)
          (nabla_invariant m j hj) (markedVertex frame) closing) :=
  (originalMayF4ApexLoop_hz_actualReturn p Bpre hR rankOne a hA diagram track correction frame
    transportEq correctionEq startFrame finishFrame g edgeFrame edgeEq frameEq).2 closing closingEq

set_option maxHeartbeats 800000 in
/-- Existence of the closing path of `originalMayF4ApexLoop_hz_actual`. -/
theorem originalMayF4ApexLoop_actual_closing
    (diagram : pathEdgeShape ⟶ (B Bpre (X p) rankOne).singNerve)
    (track : C(I, Frames Bpre (X p) rankOne)) (frame : Frames Bpre (X p) rankOne)
    (transportEq : transportIn ≫ diagram =
      movingLeg Bpre (X p) rankOne (track.comp ⟨ULift.down, continuous_uliftDown⟩))
    (startFrame : track 0 = postPE (StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence
      (A := (⟨RF.obj Bpre, hR⟩ : Sectioned (X p))) (B := (⟨RF.obj Bpre, hR⟩ : Sectioned (X p)))
      (RF.map a) hA) 1 rankOne frame)
    (finishFrame : markIn ≫ diagram =
      SSet.yonedaEquiv.symm (rfMarkedFrame Bpre (X p) rankOne frame)) :
    ∃ closing : Path (ClosedMappingTorus.realizedEnd
        (PtSSet.toSSet.map ((GammaSpace.nablaMap m).f 0)) (markedVertex frame)) (markedVertex frame),
      ∀ time, closing time = f4_realized_return (diagram ≫ toZeroA) time :=
  f4_actual_twisted_return Bpre a (X p) hR hA rankOne diagram track frame transportEq startFrame
    finishFrame

end Actual

end StableAdams.RankOneFiberDegree.CoconeGluing
