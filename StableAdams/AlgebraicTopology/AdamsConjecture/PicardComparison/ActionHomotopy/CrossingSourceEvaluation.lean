module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingSourceComposition
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.EvaluationSourceActionCofibrant
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingSourceCoefficient
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingSourceParameter

@[expose] public section

open CategoryTheory SimplicialCategory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
set_option backward.isDefEq.respectTransparency false
open private RankChain RankLaws raw bareSource dimension power from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation

variable (X : PtSSet.{1}) (m : ℕ) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

set_option maxHeartbeats 1600000 in
theorem nativeMayMixedGapSourceEvaluation_of_colours {n : ℕ} (laws : RankLaws X m) (s : RankChain X m n)
    (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n) (hac : a.as ≤ c.as)
    (hc : colour c.as.down = 0) (hb : colour b.as.down ≠ 0) :
    NativeMayMixedGapSourceEvaluation X m laws s colour a c b hac := by
  intro q x y
  have hcb : c.as < b.as := by
    by_contra! h
    exact hb (le_antisymm (hc ▸ colour.monotone h) (Fin.zero_le _))
  let F := dimension X m s
  let col := colour.comp OrderHom.id.uliftLeftMap
  let θ := nativeMayRankChainArrow X (m+1) s hac
  let i := SSet.stdSimplex.map θ
  let f := maySingularPowerFamily X (nativeMayRankStrictPrefix X (m+1) s hac)
  let t := (mayCotensorPathParameter F col c.as b.as).app (op ⦋q⦌) y
  have ev := nativeMayMixedRankBareEvaluation_atSourceComposite X m s colour a c b hac hcb hc x y
  have coeff := nativeMayMixedSourceCoefficient_atPath X m laws s colour a c b hac hc hb y
  have pair := congrArg₂ (lcomp q (a := bareSource X m s a) (b := raw X m) (c := raw X m)) ev coeff
  have action := nativeSpectrumEvaluation_sourceAction_native i f q t
  run_tac Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.Meta.whnf (← g.getType)
    let ctx ← Lean.getLCtx
    let p := (ctx.findFromUserName? `pair).get!
    let act := (ctx.findFromUserName? `action).get!
    let mid := (← Lean.Meta.whnf p.type).getAppArgs[2]!
    let args := ty.getAppArgs
    let u ← Lean.Meta.getLevel args[0]!
    g.assign (Lean.mkAppN (Lean.mkConst ``Eq.trans [u]) #[args[0]!, args[1]!, mid, args[2]!, p.toExpr, act.toExpr])

end StableAdams.EvenPicardSpectrum.MayRectification
