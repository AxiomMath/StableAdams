module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone
import all Mathlib.AlgebraicTopology.SingularSet
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.AdamsOperation
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.FrameReturn.CorrectionPath

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.RankOneFiberDegree StableAdams.RankOneFiberDegree.CoconeGluing StableAdams.SectionedSmashFibration.Fibrewise
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.RigidSubsetReedyRealization
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open private Frames in StableAdams.RankOneFiberDegree.rankOneF3_moving_frame
open private B in StableAdams.RankOneFiberDegree.frame_relative_forward
open private transportIn correctionIn edgeIn markIn movingLeg from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.GluedCocone

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "sphere" => singularLocalTwoSphere p
local notation "emb" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "base" => AFS.afsObj (kapAn p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
local notation "Φ" => realSections (Constr.RF.map
  (psiAFSTop p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))) 1 rankOne

/-- The correction, glued diagram and terminal frame simplex all use the given label. -/
theorem psiFrameLabel_markedCocone {g : GK (rankOneFactors sphere rankOne)}
    (hg : IsPsiFrameLabel p q hpq g) :
    let clock : C(ULift.{1} I, I) := ⟨ULift.down, continuous_uliftDown⟩
    ∃ (frame : StableAdams.RankOneFiberDegree.Frames base sphere rankOne) (track : C(I, StableAdams.RankOneFiberDegree.Frames base sphere rankOne))
      (correction : Path (track 1) (actP g frame)) (diagram : pathEdgeShape ⟶ (B base sphere rankOne).singNerve),
      track 0 = postP Φ (actualRankOneRigidHyp p q hpq) (actualAdams_fibφ_weak p q hpq) frame ∧
      transportIn ≫ diagram = movingLeg base sphere rankOne (track.comp clock) ∧
      correctionIn ≫ diagram = movingLeg base sphere rankOne (correction.toContinuousMap.comp clock) ∧
      edgeIn ≫ diagram = SSet.yonedaEquiv.symm (correctedFrameSimplex base sphere rankOne g frame) ∧
      markIn ≫ diagram = SSet.yonedaEquiv.symm (rfMarkedFrame base sphere rankOne frame) ∧
      (frameJ base sphere rankOne (zeroRS 1)).app (op ⦋1⦌)
        (correctedFrameSimplex base sphere rankOne g frame) = forwardFrameSimplex sphere rankOne g := by
  intro clock
  obtain ⟨_, frame, _, _, track, _, start, _, _, ⟨correction, _⟩, terminal⟩ := hg
  obtain ⟨diagram, transport, corr, edge, mark⟩ :=
    descend_markedFrame_correction_path base sphere rankOne frame.val g track correction
  exact ⟨frame.val, track, correction, diagram, start, transport, corr, edge, mark, terminal⟩

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
