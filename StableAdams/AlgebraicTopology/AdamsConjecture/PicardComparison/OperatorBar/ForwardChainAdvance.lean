module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Transported
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ParameterChainNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.EnrichedChainNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

theorem mayOperatorBarGradeAt_advance {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i j : Fin (q + 1)} (h : i ≤ j) :
    mayOperatorBarGradeAt X s j = MonoidGamma.push
      (PicardOverBase.base.map (mayOperatorBarAdvance X s h)) (mayOperatorBarGradeAt X s i) := by
  let d := mayOperatorBarAdvance X s h
  have hd : ((mayOperatorBarDiagram X).map d).app (op ⦋q⦌) (s.obj i).2 = (s.obj j).2 :=
    (s.map (homOfLE h)).2
  let G := mayGradedE (selfEqDiscreteFixedSmash X)
  change G.grade _ _ (s.obj j).2 = _
  rw [← hd]
  exact G.grade_act (PicardOverBase.base.map d) _ _

theorem mayOperatorBarEnrFwdOb_advance {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i j : Fin (q + 1)} (h : i ≤ j) (a : Fin (q + 1)) (t : simplexParameter q) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let hg : NatGrade.push d.toFun 0 (toNG (mayOperatorBarGradeAt X s i)) =
        toNG (mayOperatorBarGradeAt X s j) :=
      (congrArg (fun I ↦ toNG I) (mayOperatorBarGradeAt_advance X s h)).symm
    (show FwdOb _ _ from (mayOperatorBarEnrChain X s j t).obj a) =
      reindexOb' d.toFun 0 hg (show FwdOb _ _ from (mayOperatorBarEnrChain X s i t).obj a) := by
  intro d hg
  exact Subtype.ext (mayOperatorBarEnrObject_advance X s h a t)

theorem mayOperatorBarEnrFwdMor_advance {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    {i j : Fin (q + 1)} (h : i ≤ j) (a b : Fin (q + 1)) (hab : a ≤ b)
    (t : simplexParameter q) :
    let d := PicardOverBase.base.map (mayOperatorBarAdvance X s h)
    let hg : NatGrade.push d.toFun 0 (toNG (mayOperatorBarGradeAt X s i)) =
        toNG (mayOperatorBarGradeAt X s j) :=
      (congrArg (fun I ↦ toNG I) (mayOperatorBarGradeAt_advance X s h)).symm
    (show FwdMor _ _ from KArrowCat.arr (mayOperatorBarEnrChain X s j t) a b hab) =
      reindexMor' d.toFun 0 hg
        (show FwdMor _ _ from KArrowCat.arr (mayOperatorBarEnrChain X s i t) a b hab) := by
  intro d hg
  let f := (show FwdMor _ _ from KArrowCat.arr (mayOperatorBarEnrChain X s j t) a b hab)
  let g := reindexMor' d.toFun 0 hg
    (show FwdMor _ _ from KArrowCat.arr (mayOperatorBarEnrChain X s i t) a b hab)
  have he : f.1 = g.1 := mayOperatorBarEnrArrow_advance X s h a b hab t
  change f = g
  rcases f with ⟨f, hs, ht⟩
  rcases g with ⟨g, hs', ht'⟩
  change f = g at he
  subst g
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
