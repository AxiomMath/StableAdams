module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.DegreeOneReduction
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.CospanHomotopyPullback
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Hypotheses

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.Straighten

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option quotPrecheck false

open private unaryFibre unaryReal unaryAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "r₁" => RankOneFractureZero.rankOne
local notation "B" => (rigidBar (RF.obj Bpre) X r₁ (zeroRS 1)).singNerve
local notation "R" => (RF.obj Bpre).X.zeroGraded.fiber 1 r₁

/-- The actual unary rank-one grading fibre is its rigid-bar summand. -/
def placCorrectedRankOneUnaryFibreIso : unaryFibre p q hpq ≅ B where
  hom :=
    { app := fun _ => TypeCat.ofHom fun x => by
        rcases x with ⟨⟨i, w⟩, h⟩
        change i = r₁ at h
        subst i
        exact w
      naturality := by
        intro K L f
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨i, w⟩, h⟩
        change i = r₁ at h
        subst i
        rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun w => ⟨⟨r₁, w⟩, rfl⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext K
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨i, w⟩, h⟩
    change i = r₁ at h
    subst i
    rfl
  inv_hom_id := rfl

/-- The weak comparison to the same marked unary fibre as the original Γ argument. -/
def placCorrectedRankOneUnaryFibreEvaluation :
    unaryFibre p q hpq ⟶ (SSet.toTop ⋙ TopCat.toSSet).obj R :=
  (placCorrectedRankOneUnaryFibreIso p q hpq).hom ≫
    rigidEvalAug (RF.obj Bpre) X r₁ (zeroRS 1) ≫
      (SSet.toTop ⋙ TopCat.toSSet).map (zSecIso (RF.obj Bpre) 1 r₁).hom

theorem placCorrectedRankOneUnaryFibreEvaluation_weak :
    SSetW.IsWeakEquivalence (placCorrectedRankOneUnaryFibreEvaluation p q hpq) := by
  let hR := isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
  have h := rigidEvalAug_weak (RF.obj Bpre) X r₁ (zeroRS 1)
    (StableAdams.RigidSubsetReedyRealization.realizedRigidHyp (RF.obj Bpre) X hR 1 r₁
      (StableAdams.RigidSubsetReedyRealization.RF_realized_reedy_serre Bpre 1 r₁))
  exact (SSetW.isWeakEquivalence_of_isIso (placCorrectedRankOneUnaryFibreIso p q hpq).hom).comp
    (h.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- The actual corrected unary rank-one fibre is simply connected. -/
theorem placCorrectedRankOneUnaryFibre_simplyConnected :
    SimplyConnectedSpace (unaryReal p q hpq) := by
  let _ : SimplyConnectedSpace (SSet.toTop.obj R) :=
    segalOriginal_zero_fiber_simplyConnected p E (completedPointBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p) (pairingBaseVertex p)
      (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (StableAdams.RankOneFiberDegree.canonicalPaperPoint p)
      (markH p) (markH p) (markH p) (markL p) (markL p) (markL p)
      (markR p) (markR p) (markR p) mark0 analyticBaseVertex
      (zWeak_actual p) (alphaWeak_SN_actual p) (alphaWeak_EN_actual p) (alphaWeak_DGL_actual p)
      hpq (StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
      analyticBaseVertex analyticBaseVertex StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id r₁
  let h := StableAdams.ArithmeticFractureSquare.SerreLocal.simplyConnected_real_sing (SSet.toTop.obj R)
  exact @simplyConnected_of_weakHE _ _ _ _ (SSet.toTop.map (placCorrectedRankOneUnaryFibreEvaluation p q hpq)).hom
    (placCorrectedRankOneUnaryFibreEvaluation_weak p q hpq) h

/-- A closing path for the forward interval in the actual corrected rank-one base. -/
def placCorrectedRankOneUnaryClosing (x : unaryReal p q hpq) :
    Path (unaryAdams p q hpq x) x := by
  let h := ((simply_connected_iff_paths_homotopic (Y := (unaryReal p q hpq : Type _))).1
    (placCorrectedRankOneUnaryFibre_simplyConnected p q hpq)).1
  exact (h.joined (unaryAdams p q hpq x) x).somePath

end StableAdams.PLocalStableAdamsConjecture
