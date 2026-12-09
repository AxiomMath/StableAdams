module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.SourceOperator
import all StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.UniverseLiftComposition
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.CubeParameter
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.SourceIntervalSubdivision
import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.DiagonalComparisonCut

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (X : PtSSet.{1}) (k : ℕ) {n q : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n)
private abbrev dimChain := (OrderHom.id.uliftLeftMap : ULift.{0} (Fin (n+1)) →o Fin (n+1)).monotone.functor.op ⋙
  mayCotensorDimensionChain c

open private finiteSelection from StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
private theorem source_bound (colour : Fin (n+1) →o Fin 2) (a b : Binerve.T.{0} n) (w : (a ⟶[SSet.{0}] b) _⦋q⦌)
    (j : Fin (q+1)) : a.as.down ≤ (mayCotensorMixedSourceOperator colour a b w).toOrderHom j :=
  (mayCotensorLastSourceCut_spec colour a.as.down (finiteSelection (pathSet (w.obj j)))).2 _ (Or.inl rfl)

/-- At the first target gap the actual cotensor path parameter reads the
moving first vertex in the given starting rank simplex. -/
theorem nativeMayRankFirstOperatorFrom_mixedPath (colour : Fin (n+1) →o Fin 2)
    (a b : Binerve.T.{0} n) (r : Gap a.as.down b.as.down) (hc : ∀ z, colour z = 0 ↔ z < r.1)
    (w : (a ⟶[SSet.{0}] b) _⦋q⦌) :
    nativeMayRankFirstOperatorFrom X k c a.as.down (mayCotensorMixedSourceOperator colour a b w)
      (source_bound colour a b w) =
    stdSimplex.objEquiv ((mayCotensorPathParameter (dimChain X k c) (colour.comp OrderHom.id.uliftLeftMap)
      a.as b.as).app (op ⦋q⦌) w) := by
  rw [mayCotensorPathParameter_firstTargetGap_from _ colour r hc w]
  ext j : 3
  let read := mayCotensorFirstVertexOrderHom (mayCotensorDimensionChain c) a.as.down
  change read ⟨(mayCotensorMixedSourceOperator colour a b w).toOrderHom j,source_bound colour a b w j⟩ =
    read ⟨uMax (pathSet (w.obj j)) (pathSet_left (w.obj j)) r,(mayCotensorEtaGapCuts r w j).property⟩
  apply congrArg read
  apply Subtype.ext
  have e := congrArg (fun h : ⦋q⦌ ⟶ ⦋n⦌ => h.toOrderHom j)
    (mayCotensorMixedSourceOperator_firstTarget colour a b w r hc)
  exact e.trans (congrArg (fun h : ⦋q⦌ ⟶ ⦋n⦌ => h.toOrderHom j) (Equiv.apply_symm_apply _ _))

open private readLabel compLabel from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.UniverseLiftComposition
open private smallChain from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
attribute [local instance] symSimplicial

end StableAdams.EvenPicardSpectrum.MayRectification
