module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.SourceOperator
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.Prefix
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.SourceOperator
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainParameter

@[expose] public section

open CategoryTheory Opposite Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
set_option backward.isDefEq.respectTransparency false
open private RankChain RankLaws RankBar dimension from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
variable (X : PtSSet.{1}) (m : ℕ) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem coeff_heq {O : Type 1} [EnrichedCategory SSet.{0} O] {n q : ℕ}
    {C D : ComposableArrows (Lvl O n) n} (h : C = D) {i j : Fin (n+1)} (hij : i ≤ j) (τ : ⦋q⦌ ⟶ ⦋n⦌) :
    HEq ((lvlMap τ).map (C.map (homOfLE hij))) ((lvlMap τ).map (D.map (homOfLE hij))) := by subst D; rfl

private theorem read_subdivision {n q d : ℕ} (laws : RankLaws X m) (s : RankChain X m n)
    {a c : Fin (n+1)} (hac : a ≤ c) (τ : ⦋q⦌ ⟶ ⦋n⦌) (f : C(simplexParameter d, SM X (m+1)))
    (v : (Δ[d] : SSet.{0}) _⦋q⦌)
    (h : (nativeMayRankIntervalLabel X ((firstVertexMap (RankBar X m)).app _ s) (homOfLE hac)).comp (simplexParameterMap τ) =
      f.comp (simplexParameterMap (SSet.stdSimplex.objEquiv v))) :
    HEq ((lvlMap τ).map ((nativeMaySubdividedSmallLabelChain X m laws s).map (homOfLE hac)))
      ((nativePositiveEnrichedLabel X f).app (op ⦋q⦌) v) :=
  (coeff_heq (nativeMaySubdividedSmallLabelChain_eq X m laws s) hac τ).trans
    (heq_of_eq (nativeMaySmallRankChainLabel_read X m laws _ hac τ f v h))

private theorem parameter_map {p q r : ℕ} (θ : ⦋q⦌ ⟶ ⦋r⦌) (t : (Δ[q] : SSet.{0}) _⦋p⦌) :
    SSet.stdSimplex.objEquiv t ≫ θ = SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map θ).app (op ⦋p⦌) t) := by
  apply SSet.stdSimplex.objEquiv.symm.injective
  rw [SSet.stdSimplex.objEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

set_option maxHeartbeats 1400000 in
theorem nativeMayMixedSourceCoefficient_atPath {n q : ℕ} (laws : RankLaws X m) (s : RankChain X m n)
    (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n) (hac : a.as.down ≤ c.as.down)
    (hc : colour c.as.down = 0) (hb : colour b.as.down ≠ 0) (y : (c ⟶[SSet.{0}] b) _⦋q⦌) :
    let t := (mayCotensorPathParameter (dimension X m s) (colour.comp OrderHom.id.uliftLeftMap) c.as b.as).app (op ⦋q⦌) y
    (lvlMap (mayCotensorMixedSourceOperator colour c b y)).map
      ((nativeMaySubdividedSmallLabelChain X m laws s).map (homOfLE hac)) =
      (nativePositiveEnrichedLabel X (nativeMayRankStrictPrefix X (m+1) s hac)).app (op ⦋q⦌)
        ((SSet.stdSimplex.map (nativeMayRankChainArrow X (m+1) s hac)).app (op ⦋q⦌) t) := by
  let t := (mayCotensorPathParameter (dimension X m s) (colour.comp OrderHom.id.uliftLeftMap) c.as b.as).app (op ⦋q⦌) y
  let θ := nativeMayRankChainArrow X (m+1) s hac
  let f := nativeMayRankStrictPrefix X (m+1) s hac
  have read := nativeMayRankIntervalLabel_sourcePath X (m+1) s colour c b hac hc hb y
  exact eq_of_heq (read_subdivision X m laws s hac (mayCotensorMixedSourceOperator colour c b y) f
    ((SSet.stdSimplex.map θ).app (op ⦋q⦌) t)
    (read.trans (congrArg (fun z => f.comp (simplexParameterMap z)) (parameter_map θ t))))

end StableAdams.EvenPicardSpectrum.MayRectification
