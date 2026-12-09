module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BaseSimplyConnected
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ComparisonNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.UnaryDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SingletonGrade
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.SingletonProjection

@[expose] public section

/-! The marked Adams degree on each positive singleton fibre, at arbitrary arity. -/

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.EtaleHomotopyType.Straighten
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace StableAdams.SectionedFibrationClassification.CBar

open private sing_eq_rankOneSupport from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BaseSimplyConnected
open private endomorphism_eq_nsmul_of_mono from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "P" => completedPointBaseVertex p
local notation "S" => pairingBaseVertex p
local notation "M" => etaleBaseVertex p
local notation "pre" => AFS.afsObj (kapAn p E P S M M M)
local notation "ψ" => psiAFSTop p E P S M M M
local notation "Zat(" n "," J ")" => SSet.toTop.obj (((Constr.RF.obj pre).X.sec n J).obj (zeroRS n))

private theorem markedMultigradeBaseSimplyConnected (hpq : p ≠ q) (n : ℕ) (J : Vec n) :
    SimplyConnectedSpace Zat(n, J) :=
  tildeB_section_simplyConnected p E P S S S M M M (canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p)
    (markR p) (markR p) (markR p) mark0 analyticBaseVertex (zWeak_actual p)
    (alphaWeak_SN_actual p) (alphaWeak_EN_actual p) (alphaWeak_DGL_actual p)
    hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id J (zeroRS n)

private theorem marked_unary_full_scalar (hpq : p ≠ q) (J : Vec 1) (m : ℕ)
    (hJ : J = positiveAnalyticUnaryGrade m) (b : Zat(1, J)) :
    letI := markedMultigradeBaseSimplyConnected p q hpq 1 J
    anchoredReplacedFibreHomologyMap (RP.{1} p) (2 * (m + 1)) ψ 1 J (fullRS 1) b b =
      q ^ (m + 1) • 𝟙 _ := by
  subst J
  let _ := markedMultigradeBaseSimplyConnected p q hpq 1 (positiveAnalyticUnaryGrade m)
  have hs : sing (0 : Fin 1) = fullRS 1 := sing_eq_rankOneSupport 0
  rw [← hs]
  exact rf_principal_frame_marked_positive_scalar p q hpq m b 0

/-- In an arbitrary multigrade, the Adams degree on the fibre over a singleton
of positive complex rank m+1 is q^(m+1). -/
theorem rf_principal_frame_marked_singleton_scalar (hpq : p ≠ q)
    (n : ℕ) (J : Vec n) (i : Fin n) (m : ℕ) (hm : J.val i.succ = m + 1)
    (b : Zat(n, J)) :
    letI := markedMultigradeBaseSimplyConnected p q hpq n J
    anchoredReplacedFibreHomologyMap (RP.{1} p) (2 * (m + 1)) ψ n J (sing i) b b =
      q ^ (m + 1) • 𝟙 _ := by
  let _ := markedMultigradeBaseSimplyConnected p q hpq n J
  let K := singletonGrade n J i
  let _ : SimplyConnectedSpace Zat(1, singletonGrade n J i) :=
    markedMultigradeBaseSimplyConnected p q hpq 1 K
  let d := 2 * (m + 1)
  let R := RP.{1} p
  let e := replacedSingletonProjectionHomology pre n J i R d b
  let t := replacedSingletonBasePoint pre n J i b
  have he : IsIso e := replacedSingletonProjectionHomology_isIso pre n J i R d b
    ((isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq).singletonProduct n J)
  have h := replacedSingletonProjection_adamsSquare pre n J i R d b ψ
  let F := anchoredReplacedFibreHomologyMap R d ψ n J (sing i) b b
  let G := anchoredReplacedFibreHomologyMap R d ψ 1 (singletonGrade n J i) (fullRS 1) t t
  have hG : G = q ^ (m + 1) • 𝟙 _ :=
    marked_unary_full_scalar p q hpq K m (singletonGrade_eq_positiveAnalyticUnaryGrade J i hm) t
  change F = q ^ (m + 1) • 𝟙 _
  exact endomorphism_eq_nsmul_of_mono e F G _ h hG

end StableAdams.SectionedFibrationClassification.CBar
