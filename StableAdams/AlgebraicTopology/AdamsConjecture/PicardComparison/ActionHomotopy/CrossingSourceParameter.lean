module

import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.Prefix
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory SimplicialCategory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
set_option backward.isDefEq.respectTransparency false
open private RankChain RankLaws raw bareSource dimension power from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation

private theorem parameter_value {K L M A B : SSet.{0}} (μ : K ⊗ L ⟶ M)
    (p : M ⟶ A) (r : L ⟶ B) (i : B ⟶ A) (h : μ ≫ p = CartesianMonoidalCategory.snd K L ≫ r ≫ i)
    {U : SimplexCategoryᵒᵖ} (x : K.obj U) (y : L.obj U) :
    p.app U (μ.app U (x,y)) = i.app U (r.app U y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h U) ((x,y) : (K ⊗ L).obj U)

variable (X : PtSSet.{1}) (m : ℕ) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem dimension_arrow {n : ℕ} (s : RankChain X m n) (a c : Binerve.T.{0} n) (hac : a.as ≤ c.as) :
    (dimension X m s).map (homOfLE hac).op = nativeMayRankChainArrow X (m+1) s hac := rfl

set_option maxHeartbeats 1200000 in
private theorem native_ev_value {n q : ℕ} (s : RankChain X m n) (colour : Fin (n+1) →o Fin 2)
    (a b : Binerve.T.{0} n) (w : (a ⟶[SSet.{0}] b) _⦋q⦌) :
    (nativeMayMixedRankBareEvaluation X m s colour a b).app (op ⦋q⦌) w =
      (nativeSpectrumCotensorEvaluation (SSet.stdSimplex.obj ((dimension X m s).obj (op a.as))) (power X m)).app (op ⦋q⦌)
        ((mayCotensorPathParameter (dimension X m s) (colour.comp OrderHom.id.uliftLeftMap) a.as b.as).app (op ⦋q⦌) w) := by
  unfold nativeMayMixedRankBareEvaluation mayCotensorPathEvaluation
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  -- Supply reflexivity directly. The kernel checks the two presentations of the native hom.
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← goal.getType
    let args := target.getAppArgs
    let level ← Lean.Meta.getLevel args[0]!
    goal.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [level]) args[0]! args[1]!)

private theorem native_par_source {n q : ℕ} (s : RankChain X m n) (colour : Fin (n+1) →o Fin 2)
    (a c b : Binerve.T.{0} n) (hac : a.as ≤ c.as) (hcb : c.as < b.as) (hc : colour c.as.down = 0)
    (x : (a ⟶[SSet.{0}] c) _⦋q⦌) (y : (c ⟶[SSet.{0}] b) _⦋q⦌) :
    (mayCotensorPathParameter (dimension X m s) (colour.comp OrderHom.id.uliftLeftMap) a.as b.as).app (op ⦋q⦌)
      ((eComp SSet.{0} a c b).app (op ⦋q⦌) (x,y)) =
    (SSet.stdSimplex.map (nativeMayRankChainArrow X (m+1) s hac)).app (op ⦋q⦌)
      ((mayCotensorPathParameter (dimension X m s) (colour.comp OrderHom.id.uliftLeftMap) c.as b.as).app (op ⦋q⦌) y) := by
  let F := dimension X m s
  let col := colour.comp OrderHom.id.uliftLeftMap
  rw [← dimension_arrow X m s a c hac]
  exact parameter_value (eComp SSet.{0} a c b) (mayCotensorPathParameter F col a.as b.as) (mayCotensorPathParameter F col c.as b.as)
    (SSet.stdSimplex.map (F.map (homOfLE hac).op)) (mayCotensorPathParameter_comp_zero F col hac hcb hc) (U := op ⦋q⦌) x y

set_option maxHeartbeats 800000 in
theorem nativeMayMixedRankBareEvaluation_atSourceComposite {n q : ℕ} (s : RankChain X m n)
    (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n) (hac : a.as ≤ c.as)
    (hcb : c.as < b.as) (hc : colour c.as.down = 0)
    (x : (a ⟶[SSet.{0}] c) _⦋q⦌) (y : (c ⟶[SSet.{0}] b) _⦋q⦌) :
    (nativeMayMixedRankBareEvaluation X m s colour a b).app (op ⦋q⦌) ((eComp SSet.{0} a c b).app (op ⦋q⦌) (x,y)) =
      (nativeSpectrumCotensorEvaluation (SSet.stdSimplex.obj ((dimension X m s).obj (op a.as))) (power X m)).app (op ⦋q⦌)
        ((SSet.stdSimplex.map (nativeMayRankChainArrow X (m+1) s hac)).app (op ⦋q⦌)
          ((mayCotensorPathParameter (dimension X m s) (colour.comp OrderHom.id.uliftLeftMap) c.as b.as).app (op ⦋q⦌) y)) := by
  exact (native_ev_value X m s colour a b ((eComp SSet.{0} a c b).app (op ⦋q⦌) (x,y))).trans
    (congrArg ((nativeSpectrumCotensorEvaluation (SSet.stdSimplex.obj ((dimension X m s).obj (op a.as))) (power X m)).app (op ⦋q⦌))
      (native_par_source X m s colour a c b hac hcb hc x y))

end StableAdams.EvenPicardSpectrum.MayRectification
