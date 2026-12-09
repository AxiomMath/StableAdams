module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.ColoredPath
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.ColoredPath
import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FirstTargetVertex
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.SourceIntervalInitial

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private dimChain source_bound from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.ColoredPath
variable (X : PtSSet.{1}) (k : ℕ) {n q : ℕ}
    (s : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n)

theorem nativeMayRankFirstOperatorFrom_changeSource {a c : Fin (n+1)} (hac : a ≤ c)
    (τ : ⦋q⦌ ⟶ ⦋n⦌) (h : ∀ j, c ≤ τ.toOrderHom j) :
    nativeMayRankFirstOperatorFrom X k s c τ h ≫ nativeMayRankChainArrow X k s hac =
      nativeMayRankFirstOperatorFrom X k s a τ (fun j => hac.trans (h j)) := by
  ext j : 3
  exact (StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.α_apply_comp (nativeMayRankOrdinalChain s) hac (h j) 0).symm

theorem nativeMayRankFirstOperatorFrom_sourcePath (colour : Fin (n+1) →o Fin 2)
    (a c b : Binerve.T.{0} n) (hac : a.as.down ≤ c.as.down) (hc : colour c.as.down = 0)
    (hb : colour b.as.down ≠ 0) (y : (c ⟶[SSet.{0}] b) _⦋q⦌) :
    nativeMayRankFirstOperatorFrom X k s a.as.down (mayCotensorMixedSourceOperator colour c b y)
        (fun j => hac.trans (source_bound colour c b y j)) =
      stdSimplex.objEquiv ((mayCotensorPathParameter (dimChain X k s) (colour.comp OrderHom.id.uliftLeftMap)
        c.as b.as).app (op ⦋q⦌) y) ≫ nativeMayRankChainArrow X k s hac := by
  exact (nativeMayRankFirstOperatorFrom_changeSource X k s hac _ (source_bound colour c b y)).symm.trans
    (congrArg (· ≫ nativeMayRankChainArrow X k s hac)
      (nativeMayRankFirstOperatorFrom_mixedPath X k s colour c b (mayPrismFirstTargetGap colour hc hb)
        (mayPrismFirstTargetGap_cut colour hc hb) y))

theorem nativeMayRankIntervalLabel_sourcePath {a : Fin (n+1)} (colour : Fin (n+1) →o Fin 2)
    (c b : Binerve.T.{0} n) (hac : a ≤ c.as.down) (hc : colour c.as.down = 0)
    (hb : colour b.as.down ≠ 0) (y : (c ⟶[SSet.{0}] b) _⦋q⦌) :
    (nativeMayRankIntervalLabel X ((firstVertexMap (selfEqRankSing X k)).app _ s) (homOfLE hac)).comp
      (simplexParameterMap (mayCotensorMixedSourceOperator colour c b y)) =
      (nativeMayRankStrictPrefix X k s hac).comp (simplexParameterMap
        (stdSimplex.objEquiv ((mayCotensorPathParameter (dimChain X k s) (colour.comp OrderHom.id.uliftLeftMap)
          c.as b.as).app (op ⦋q⦌) y) ≫ nativeMayRankChainArrow X k s hac)) := by
  have read := nativeMayRankSourceInterval_subdivision_read X k s (le_refl a) hac
    (mayCotensorMixedSourceOperator colour c b y) (fun j => hac.trans (source_bound colour c b y j))
  rw [nativeMayRankSourceInterval_from_self X k s hac] at read
  let a' : Binerve.T.{0} n := ⟨⟨a⟩⟩
  exact read.trans (congrArg (fun z => (nativeMayRankStrictPrefix X k s hac).comp (simplexParameterMap z))
    (nativeMayRankFirstOperatorFrom_sourcePath X k s colour a' c b hac hc hb y))

end StableAdams.EvenPicardSpectrum.MayRectification
