module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BaseSimplyConnected
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BaseSimplyConnected
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ComparisonNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.RankOneDetector

@[expose] public section

/-!
# Adams degree at the original marked arithmetic fibres

The marking is the one used by the rank-one principal frame comparison
in the proof of Theorem 5.12. The same marked comparison gives the degree in
every positive unary grade.
-/

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.EtaleHomotopyType.Straighten
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero (rankOne)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

namespace StableAdams.SectionedFibrationClassification.CBar

open private markedBaseSimplyConnected sing_eq_rankOneSupport from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BaseSimplyConnected
open private markedAnalyticRationalVertex from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "P" => completedPointBaseVertex p
local notation "S" => pairingBaseVertex p
local notation "M" => etaleBaseVertex p
local notation "pre" => AFS.afsObj (kapAn p E P S M M M)
local notation "ψ" => psiAFSTop p E P S M M M
local notation "Zat" J => SSet.toTop.obj (((Constr.RF.obj pre).X.sec 1 J).obj (zeroRS 1))

/-- On the actual principal-frame marked row, every positive unary grade
has top Adams degree `q^(m+1)`. -/
theorem rf_principal_frame_marked_positive_scalar (hpq : p ≠ q) (m : ℕ)
    (b : Zat (positiveAnalyticUnaryGrade m)) (j : Fin 1) :
    letI := markedBaseSimplyConnected p q hpq (positiveAnalyticUnaryGrade m)
    anchoredReplacedFibreHomologyMap (RP.{1} p) (2 * (m + 1)) ψ 1 (positiveAnalyticUnaryGrade m)
      (sing j) b b = q ^ (m + 1) • 𝟙 _ := by
  let _ := markedBaseSimplyConnected p q hpq (positiveAnalyticUnaryGrade m)
  rw [sing_eq_rankOneSupport]
  let hzR := StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p)
  let hd := selectedPositiveUnaryAFS_hasRationalFibreDetector p E P S S S M M M (canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p)
    (markR p) (markR p) (markR p) mark0 analyticBaseVertex (zWeak_actual p)
    (alphaWeak_SN_actual p) (alphaWeak_EN_actual p) (alphaWeak_DGL_actual p)
    hpq hzR m analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id
  let _ := hd.1
  let _ := hd.2.choose
  let x : SSet.toTop.obj (((pre).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)) :=
    Classical.choice inferInstance
  let z : rationalSourceRealization.obj
      (((hatAn p E P S M M).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)) :=
    Classical.choice inferInstance
  let w := markedAnalyticRationalVertex m
  exact positiveUnaryAFS_adamsFibre_scalar p E P S M M M hpq (zWeak_actual p) m hd x b z w

end StableAdams.SectionedFibrationClassification.CBar
