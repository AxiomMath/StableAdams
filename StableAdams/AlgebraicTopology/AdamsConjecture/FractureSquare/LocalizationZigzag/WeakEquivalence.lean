module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual fracture square is weakly equivalent to `componentwisePLocalization p (glDiskRigidSections … analyticBaseVertex)` at the marks

The archived `weaklyEquivalent_afsKapAn_plTop` specialized, unchanged, to the actual ladder inputs
and the literal terminal marks (`eT₃ := analyticBaseVertex`). Provenance: fracture-adams κ r956.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory MonoidalCategory
open StableAdams.EtaleHomotopyType.Straighten StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

theorem weaklyEquivalent_afsKapAn_plTop_marked (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime]
    (hpq : p ≠ q) :
    RigSObj.WeaklyEquivalent
      (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.afsObj (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p
        (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)))
      (StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex)) :=
  StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder.weaklyEquivalent_afsKapAn_plTop (p := p)
    (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS₁ := pairingBaseVertex p) (eS := pairingBaseVertex p)
    (eS₃ := pairingBaseVertex p) (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
    (v := StableAdams.RankOneFiberDegree.canonicalPaperPoint p) (eH₁ := markH p) (eH := markH p) (eH₃ := markH p)
    (eL₁ := markL p) (eL := markL p) (eL₃ := markL p) (eR₁ := markR p) (eR := markR p)
    (eR₃ := markR p) (e0 := mark0) (eT := analyticBaseVertex)
    (hz := zWeak_actual p) (hαS := alphaWeak_SN_actual p) (hαE := alphaWeak_EN_actual p)
    (hαG := alphaWeak_DGL_actual p) (hpq := hpq)
    (hzR := StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
    (eT₁ := analyticBaseVertex) (eT₃ := analyticBaseVertex) (hzT := StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
