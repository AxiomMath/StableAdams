module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.Grade
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.EtaleHomotopyType.Straighten
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "P" => completedPointBaseVertex p
local notation "S" => pairingBaseVertex p
local notation "M" => etaleBaseVertex p
local notation "pre" => AFS.afsObj (kapAn p E P S M M M)
local notation "J₁" => StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.rankOne
local notation "Zat" J => SSet.toTop.obj (((Constr.RF.obj pre).X.sec 1 J).obj (zeroRS 1))
local notation "Z" => Zat J₁

private theorem sing_eq_rankOneSupport (j : Fin 1) : sing j = rankOneSupport := by
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  apply RigidSubset.ext
  apply Finset.ext
  intro k
  fin_cases k <;> decide

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem markedBaseSimplyConnected (hpq : p ≠ q) (J : Vec 1) :
    SimplyConnectedSpace (Zat J) :=
  tildeB_section_simplyConnected p E P S S S M M M (canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p)
    (markR p) (markR p) (markR p) mark0 analyticBaseVertex (zWeak_actual p)
    (alphaWeak_SN_actual p) (alphaWeak_EN_actual p) (alphaWeak_DGL_actual p)
    hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id J (zeroRS 1)

theorem rf_principal_frame_marked_base_simplyConnected (hpq : p ≠ q) :
    SimplyConnectedSpace Z :=
  markedBaseSimplyConnected p q hpq J₁

end StableAdams.SectionedFibrationClassification.CBar
