module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.LoopMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.PositivePrism
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.LocalizedTwoSphere.PositiveBar
open StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.KanQuillen

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev μ : KContinuous₂ (fun x y : M X k => x*y) := kcont_mul_seq
private abbrev mark := positiveBasepoint (M X k) (μ X k)
private abbrev S := TopCat.toSSet.obj (TopCat.of (M X k))

def selfEqRankMonoidRealLoop : C(|S X k|, Path (mark X k) (mark X k)) :=
  singularPositiveLoop (M X k) (μ X k)

theorem selfEqRankMonoidRealLoop_weak :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (selfEqRankMonoidRealLoop X k) :=
  singularPositiveLoop_weak _ _ (selfEqRankMonoidRightMultiply_weak X k)

theorem selfEqRankMonoidRealLoop_apply (x : |S X k|) (t : unitInterval) :
    selfEqRankMonoidRealLoop X k x t = realPrism (selfEqRankMonoidBarEdgeFamily X k) (x,t) := by
  exact (realPrism_pre (parameterIso (M X k)).inv (positivePrism (M X k) (μ X k)) x t).symm.trans
    (congrArg (fun h => realPrism h (x,t)) (selfEqRankMonoidPositivePrism X k))

theorem selfEqRankMonoidRealLoop_stabilize (x : |S X k|) (t : unitInterval) :
    rz (selfEqRankMonoidBarTensor X k).singNerveMap (selfEqRankMonoidRealLoop X k x t) =
      selfEqRankMonoidRealLoop X (k+1) (rz (selfEqRankMonoidSingStep X k) x) t := by
  rw [selfEqRankMonoidRealLoop_apply, selfEqRankMonoidRealLoop_apply, ← realPrism_post,
    selfEqRankMonoidBarEdgeFamily_stabilize, realPrism_pre]

end StableAdams.EvenPicardSpectrum
