module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.BarOrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.ZigzagOrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.Generator
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.Equivalence
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.LevelPi1
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.ClosingLoop
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClassChangeVertex
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClassClosingHomotopy
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClassNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.EtaleHomotopyType.Straighten

namespace StableAdams.PLocalStableAdamsConjecture

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "emb" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "pre" => arithmeticFractureBGL p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "adams" => fracAdamsMap p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "sphere" => singularLocalTwoSphere p
local notation "sec" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "action" => rfZeroRigidBarGammaAdams pre adams sphere sec (fractureAdamsOperation_isEquiv p q hpq)
local notation "singular" => singAdams p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "evaluation" => rfZeroRigidBarGammaEval pre sphere sec
local notation "square" => original_rf_zero_gamma_eval_adams pre adams sphere sec (fractureAdamsOperation_isEquiv p q hpq)
local notation "unitSquare" => uB_adams p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "inc" => RankOneFractureZero.incl p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "original" => (RankOneFractureZero.adams p emb (completedPointBaseVertex p) (pairingBaseVertex p)
  (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).f
local notation "point" => (SSet.toTop.map inc).hom (RealizationPiZero.vertex (closedVertex p q hpq))
local notation "unitMap" => uB (RankOneFractureZero.base p emb (completedPointBaseVertex p) (pairingBaseVertex p)
  (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).E
local notation "realMapOf" => ClosedMappingTorus.realizedSpectrumMap

theorem singularMarkedPoint_piOne_subsingleton :
    Subsingleton (HomotopyGroup (Fin 1) _
      (realMapOf (GammaSpace.nablaMap unitMap) point)) := by
  let row := (RankOneFractureZero.base p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).E
  let levelIso := PtSSet.toSSet.mapIso row.nablaZeroIso
  let read := (SSet.toTop.map levelIso.hom).hom
  have hRead : IsWeakHomotopyEquivalence read := SSetW.isWeakEquivalence_of_isIso levelIso.hom
  let _ := segalOriginal_zero_level_piOne_subsingleton p emb (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
    (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
    (markH p) (markH p) (markH p) (markL p) (markL p) (markL p) (markR p) (markR p) (markR p)
    mark0 analyticBaseVertex (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p)
    (alphaWeak_DGL_actual p) hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id (read point)
  let _ : Subsingleton (HomotopyGroup (Fin 1) _ point) := (hRead.2 0 point).1.subsingleton
  have unitWeak : IsWeakHomotopyEquivalence (realMapOf (GammaSpace.nablaMap unitMap)) :=
    SegalSpectrification.nabla_isLevelWeakEquivalence unitMap (uB_weak row) 0
  exact (unitWeak.2 0 point).2.subsingleton

open Path.Homotopic.Quotient in
private theorem closingHomotopic {X : Type*} [TopologicalSpace X] {x y : X}
    (trivial : Subsingleton (HomotopyGroup (Fin 1) X y)) (first second : Path x y) :
    first.Homotopic second := by
  let _ := (homotopyGroupEquivFundamentalGroupOfUnique (X := X) (x := y) (Fin 1)).subsingleton_congr.mp trivial
  have cancel : trans (symm (mk first)) (mk second) = refl y :=
    congrArg CategoryTheory.End.asHom (Subsingleton.elim (α := FundamentalGroup X y) (.of _) (.of _))
  apply eq.mp
  have projected := congrArg (trans (mk first)) cancel
  simpa only [← trans_assoc, trans_symm, refl_trans, trans_refl] using projected.symm

theorem rfZeroRigidBarGammaEval_hlift_at_markedFrame
    (vertex : realizedZero ((rfZeroRigidBarGamma pre sphere sec).nabla : Spectrum.{1}))
    (marked : Joined (realMapOf (GammaSpace.nablaMap evaluation) vertex)
      (realMapOf (GammaSpace.nablaMap unitMap) point))
    (closing : Path (ClosedMappingTorus.realizedEnd
      (PtSSet.toSSet.map ((GammaSpace.nablaMap action).f 0)) vertex) vertex) :
    stableHomotopyGroupMap (GammaSpace.nablaMap (cylMap action singular evaluation square)) 1
        (torusClass action vertex closing) =
      stableHomotopyGroupMap (GammaSpace.nablaMap (cylMap original singular unitMap unitSquare)) 1
        (stableTrace _ (originalClosingLoop p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
          (closedVertex p q hpq) (closedClosing p q hpq))) := by
  obtain ⟨path⟩ := marked
  obtain ⟨positive, originalTrace⟩ := originalClosingLoop_eq_forwardTorusClass p q hpq
  rw [originalTrace, torusClass_natural original singular unitMap unitSquare,
    torusClass_natural action singular evaluation square]
  obtain ⟨transported, image⟩ := torusClass_changeVertex singular path
    (ClosedMappingTorus.mapClosingPath _ _ (realMapOf (GammaSpace.nablaMap evaluation))
      (realized_square action singular evaluation square) vertex closing)
  exact image.symm.trans (torusClass_eq_of_closingHomotopic _ _
    (closingHomotopic (singularMarkedPoint_piOne_subsingleton p q hpq) transported _))

end StableAdams.PLocalStableAdamsConjecture
