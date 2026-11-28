module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.Basic
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.TopologicalPLocalization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGL
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationDetectorTransfer
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationFiberMono
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.RankOneGLDetector
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive unary arithmetic fracture fibre detection

The GL localized-to-rational detector transports through the actual
endpoint anchors and the comparison to the arithmetic fracture row.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.Totalization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace StableAdams.RankOneFiberDegree

abbrev positiveUnaryTopGLBase (m : ℕ) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :=
  SSet.toTop.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))

theorem positiveUnaryTopGL_pUBase_simplyConnected (p m : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    SimplyConnectedSpace (PUp p (TopCat.toSSet.obj (positiveUnaryTopGLBase m eT))) := by
  let Y := positiveUnaryTopGLBase m eT
  let _ : SimplyConnectedSpace Y := sc_topSec eT (positiveAnalyticUnaryGrade m) (positiveAnalyticUnaryGrade_ne_zero m) (zeroRS 1)
  let _ := sc_sing Y
  let x : (TopCat.toSSet.obj Y) _⦋0⦌ :=
    TopCat.toSSetObj₀Equiv.symm (Classical.choice (inferInstance : Nonempty Y))
  have h := pi01_of_sc (TopCat.toSSet.obj Y)
  exact simplyConnected_PU p _ x h.1 h.2
    (fgπ_sing Y (fin_topSec eT (positiveAnalyticUnaryGrade m) (positiveAnalyticUnaryGrade_ne_zero m) (zeroRS 1)) x)

theorem positiveUnaryTopGL_rationalBase_simplyConnected (m : ℕ)
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    SimplyConnectedSpace (rationalRealization.obj (TopCat.toSSet.obj (positiveUnaryTopGLBase m eT))) := by
  let Y := positiveUnaryTopGLBase m eT
  let _ : SimplyConnectedSpace Y := sc_topSec eT (positiveAnalyticUnaryGrade m) (positiveAnalyticUnaryGrade_ne_zero m) (zeroRS 1)
  let b : Y := Classical.choice (inferInstance : Nonempty Y)
  exact (sc_sing_ratSing ⟨Y, b⟩).2

attribute [local instance] positiveUnaryTopGL_pUBase_simplyConnected
  positiveUnaryTopGL_rationalBase_simplyConnected

theorem positiveUnaryPL_rationalBase_simplyConnected (m : ℕ) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    SimplyConnectedSpace (rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))) := by
  let Y := rationalRealization.obj (TopCat.toSSet.obj (positiveUnaryTopGLBase m eT))
  let _ : SimplyConnectedSpace Y := positiveUnaryTopGL_rationalBase_simplyConnected m eT
  exact sc_sing Y

theorem positiveUnaryPL_rationalFibreHomologyMap_mono (p m : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (b : SSet.toTop.obj
      (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (d : rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))) :
    letI := positiveUnaryPL_rationalBase_simplyConnected m eT
    Mono (plRationalFibreHomologyMap p (RP.{1} p) (2 * m + 2)
      (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) 1 (positiveAnalyticUnaryGrade m) rankOneSupport b d) := by
  let _ := positiveUnaryPL_rationalBase_simplyConnected m eT
  let G := glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT
  let KB := SR.obj ((G.X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))
  let _ : SimplyConnectedSpace (PUp p KB) := positiveUnaryTopGL_pUBase_simplyConnected p m eT
  let _ : SimplyConnectedSpace (rationalRealization.obj KB) := positiveUnaryTopGL_rationalBase_simplyConnected m eT
  let Y := positiveUnaryTopGLBase m eT
  let _ := sc_topSec eT (positiveAnalyticUnaryGrade m) (positiveAnalyticUnaryGrade_ne_zero m) (zeroRS 1)
  let y : Y := Classical.choice inferInstance
  refine plRationalFibreHomologyMap_mono_of_pU p (RP.{1} p) (2 * m + 2) G 1
    (positiveAnalyticUnaryGrade m) rankOneSupport b d ?_
  exact anchoredPURationalFibreHomologyMap_mono p (RP.{1} p) (2 * m + 2)
    (TopCat.toSSet.map (positiveUnaryTopGLProjection m eT))
    (realPt _ (strictFibreSingularBase y)) _ _
    (positiveUnaryTopGL_rationalFibreProjection_mono p m eT y)


theorem actualPositiveUnaryPLocTop_afsRationalFibreHomologyMap_mono (p m : ℕ) [Fact p.Prime]
    (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (completionFunctor₀ p)))
    (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (completionFunctor₀ p)) eR₁ eR))
    [SimplyConnectedSpace (rationalSourceRealization.obj
      (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))]
    (x : SSet.toTop.obj
      (((afsObj (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫ tGL (unitTop p) eT₃ eR₃)).X.sec
        1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (z : rationalSourceRealization.obj
      (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :
    Mono (afsRationalFibreHomologyMap (RP.{1} p) (2 * m + 2)
      (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫ tGL (unitTop p) eT₃ eR₃)
      1 (positiveAnalyticUnaryGrade m) rankOneSupport x z) := by
  let scP := plTop_section_simplyConnected p eT₃ (positiveAnalyticUnaryGrade m) (zeroRS 1)
  let scR := positiveUnaryPL_rationalBase_simplyConnected m eT₃
  let _ := scP
  let _ := scR
  let scEN : SimplyConnectedSpace (rationalSourceRealization.obj
    (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :=
    inferInstance
  let y : SSet.toTop.obj
      (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)).X.sec 1
        (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)) :=
    Classical.choice inferInstance
  let w : rationalSourceRealization.obj
      (SR.obj (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.sec 1
        (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :=
    Classical.choice inferInstance
  let f := rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃
  let η := tGL (unitTop p) eT₃ eR₃
  let β := betaGLtop p eT₃ eR₃
  let hβ := betaGLtop_unit p eT₃ eR₃
  let hC := (adams_pLocalizationTop_final p eT eT₁ eT₃ eR₁ eR eR₃ hzT hzR (topENVtx eT₁)).2.2
  let cmp := @cmpHom_afsRationalFibreHomologyMap_mono p _ _ _ _ f η β hβ hC (RP.{1} p) _
    (2 * m + 2) 1 (positiveAnalyticUnaryGrade m) rankOneSupport scP scEN scR
  let cmpX := cmp x
  let cmpY := cmpX y
  let cmpZ := cmpY z
  let cmpW := cmpZ w
  exact cmpW (positiveUnaryPL_rationalFibreHomologyMap_mono p m eT₃ y w)

theorem actualPositiveUnaryPLocTop_hasAFSRationalFibreDetector (p m : ℕ) [Fact p.Prime]
    (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (completionFunctor₀ p)))
    (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
    (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (completionFunctor₀ p)) eR₁ eR))
    [SimplyConnectedSpace (rationalSourceRealization.obj
      (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))] :
    HasAFSRationalFibreDetector (RP.{1} p) (2 * m + 2)
      (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫ tGL (unitTop p) eT₃ eR₃)
      1 (positiveAnalyticUnaryGrade m) rankOneSupport := by
  have hC := (adams_pLocalizationTop_final p eT eT₁ eT₃ eR₁ eR eR₃
    hzT hzR (topENVtx eT₁)).2.2
  let _ := plTop_section_simplyConnected p eT₃ (positiveAnalyticUnaryGrade m) (zeroRS 1)
  have hA := sc_of_weq_rev
    (realizedSectionMap (pLocHomTop p eT₁ eT₃ eR₃) 1 (positiveAnalyticUnaryGrade m) (zeroRS 1)).hom
    (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (hC 1 (positiveAnalyticUnaryGrade m) (zeroRS 1)))
  refine ⟨hA, inferInstance, ?_⟩
  intro x z
  exact actualPositiveUnaryPLocTop_afsRationalFibreHomologyMap_mono p m eT eT₁ eT₃ eR₁ eR eR₃ hzT hzR x z

end StableAdams.RankOneFiberDegree
