module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.Generator
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.DegreeOneReduction
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.EtaleHomotopyType.Straighten

namespace StableAdams.PLocalStableAdamsConjecture

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "emb" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "pre" => arithmeticFractureBGL p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "base" => RankOneFractureZero.base p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "grade" => RankOneFractureZero.rankOne
local notation "sphere" => singularLocalTwoSphere p
local notation "sec" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "evaluation" => rfZeroRigidBarGammaEval pre sphere sec
local notation "fibreInc" => fv base 1 grade
local notation "sr" => SSet.toTop ⋙ TopCat.toSSet

private theorem rankOneEvalLevelJoined
    (frame : (rigidBar (RF.obj pre) sphere grade (zeroRS 1)).singNerve _⦋0⦌) :
    Joined (vertex ((PtSSet.toSSet.map ((evaluation).hom.app (FinPt.of 1))).app _
        ⟨grade, frame⟩))
      (vertex ((sSetTopAdj.unit.app _).app _
        ((fibreInc).app _ (closedVertex p q hpq)))) := by
  let _ := segalOriginal_zero_fiber_simplyConnected p emb (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id grade
  let _ := StableAdams.ArithmeticFractureSquare.SerreLocal.simplyConnected_real_sing (SSet.toTop.obj ((base).fiber 1 grade))
  let first := (((sr).map (zSecIso (RF.obj pre) 1 grade).hom).app (op ⦋0⦌))
    ((rigidEvalAug (RF.obj pre) sphere grade (zeroRS 1)).app _ frame)
  let last := (sSetTopAdj.unit.app ((base).fiber 1 grade)).app _ (closedVertex p q hpq)
  let inclusion := (sr).map fibreInc
  let _ : PathConnectedSpace (SSet.toTop.obj ((sr).obj ((RF.obj pre).X.zeroGraded.fiber 1 grade))) :=
    inferInstanceAs (PathConnectedSpace (SSet.toTop.obj (TopCat.toSSet.obj
      (SSet.toTop.obj ((base).fiber 1 grade)))))
  have joined := (PathConnectedSpace.joined (vertex first) (vertex last)).map
    (SSet.toTop.map inclusion).hom.continuous
  rw [← vertex_naturality, ← vertex_naturality] at joined
  have nat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.unit.naturality fibreInc) (op ⦋0⦌))
    (closedVertex p q hpq)
  change Joined (vertex ((zeroRigidBarEvalPiece (RF.obj pre) sphere 1 grade).app _ frame)) _
  unfold zeroRigidBarEvalPiece zeroCoefficientTargetInclusion
  rw [Functor.map_comp]
  exact nat ▸ joined

noncomputable abbrev correctedVertexAtZero (row : GammaSpace.{1})
    (v : (PtSSet.toSSet.obj (row.obj.obj (FinPt.of 1))) _⦋0⦌) :=
  vertex ((PtSSet.toSSet.map row.nablaZeroIso.inv).app _ v)

private theorem atZero_natural {source target : GammaSpace.{1}} (map : source ⟶ target)
    (v : (PtSSet.toSSet.obj (source.obj.obj (FinPt.of 1))) _⦋0⦌) :
    ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap map) (correctedVertexAtZero source v) =
      correctedVertexAtZero target ((PtSSet.toSSet.map (map.hom.app (FinPt.of 1))).app _ v) := by
  unfold correctedVertexAtZero
  exact (vertex_naturality (PtSSet.toSSet.map ((GammaSpace.nablaMap map).f 0)) _).symm

private theorem atZero_joined (row : GammaSpace.{1}) {v w : (PtSSet.toSSet.obj
    (row.obj.obj (FinPt.of 1))) _⦋0⦌} (joined : Joined (vertex v) (vertex w)) :
    Joined (correctedVertexAtZero row v) (correctedVertexAtZero row w) := by
  unfold correctedVertexAtZero
  rw [vertex_naturality _ v, vertex_naturality _ w]
  exact joined.map (SSet.toTop.map (PtSSet.toSSet.map row.nablaZeroIso.inv)).hom.continuous

theorem correctedRankOneVertex_eval_joined
    (frame : (rigidBar (RF.obj pre) sphere grade (zeroRS 1)).singNerve _⦋0⦌) :
    Joined (ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap evaluation)
      (correctedVertexAtZero (rfZeroRigidBarGamma pre sphere sec) ⟨grade, frame⟩))
      (ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap (uB (base).E))
        ((SSet.toTop.map (RankOneFractureZero.incl p emb (completedPointBaseVertex p) (pairingBaseVertex p)
          (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))).hom (vertex (closedVertex p q hpq)))) := by
  rw [← vertex_naturality (RankOneFractureZero.incl p emb (completedPointBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)) (closedVertex p q hpq)]
  change Joined _ (ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap (uB (base).E))
    (correctedVertexAtZero (base).E ((fibreInc).app _ (closedVertex p q hpq))))
  rw [atZero_natural, atZero_natural]
  exact atZero_joined _ (rankOneEvalLevelJoined p q hpq frame)

end StableAdams.PLocalStableAdamsConjecture
