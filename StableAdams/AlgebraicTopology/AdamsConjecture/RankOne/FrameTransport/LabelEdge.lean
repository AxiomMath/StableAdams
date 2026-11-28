module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.FrameEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Diagram
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.MovingFrameEvaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.FrameBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.RankOneFiberDegree

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime]
  (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R" => Constr.RF.obj Bpre
local notation "U" => zeroRS 1
local notation "D" => (R).X.sec 1 rankOne ⋙ SSet.toTop
local notation "L" => ((Bpre).X.sec 1 rankOne).obj U
local notation "ηsec" => (StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (Constr.ηR.app Bpre) 1 rankOne).app U
local notation "i" => (rankOneZeroSectionIso p E eP eS eE e₁ e₃).hom

local notation "d₁" => op ⦋1⦌
local notation "W" => SSet.toTop.obj (((R).X.sec 1 rankOne).obj U)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem rf_principal_frame_marked_edge
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (rankOneFactors X rankOne) D)
    (x : (L).obj (op ⦋0⦌))
    (f : PFib H (SSet.toTop.map ηsec (vertex x)))
    (g : GK (rankOneFactors X rankOne)) :
    let edge := correctedFrameSimplex Bpre X rankOne g f.val
    (frameJ Bpre X rankOne U).app d₁ edge = forwardFrameSimplex X rankOne g ∧
      TopCat.toSSetObjEquiv W d₁
        (((rigidEvalNat R X rankOne).app U).app d₁ edge) =
        ContinuousMap.const _ (SSet.toTop.map ηsec (vertex x)) := by
  intro edge
  obtain ⟨hf, _⟩ := rf_principal_frame_source_unit p E eP eS eE e₁ e₃ X H x f
  refine ⟨frameJ_correctedFrameSimplex Bpre X rankOne g f.val, ?_⟩
  exact (rankOneF3_evaluate_correctedFrameSimplex Bpre X rankOne f.val g).trans
    (congrArg (ContinuousMap.const _) hf)

end StableAdams.SectionedFibrationClassification.CBar
