module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

abbrev mayOperatorBarDiagram := rectifiedTotalDiagram (inversePairLabelMay X)

def mayOperatorBarTagAt {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) : CoCart.FinS.{1} :=
  (s.obj i).1

def mayOperatorBarGradeAt {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) :
    StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec (ULift.down (mayOperatorBarTagAt X s i)).n :=
  (mayGradedE (selfEqDiscreteFixedSmash X)).grade (ULift.down (mayOperatorBarTagAt X s i)).n (op ⦋q⦌)
    (s.obj i).2

def mayOperatorBarSkip {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) :
    mayOperatorBarTagAt X s 0 ⟶ mayOperatorBarTagAt X s i :=
  (s.map (homOfLE (Fin.zero_le i))).1

theorem mayOperatorBarGradeAt_push {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) :
    mayOperatorBarGradeAt X s i =
      MonoidGamma.push (PicardOverBase.base.map (mayOperatorBarSkip X s i))
        (mayOperatorBarGrade X s) := by
  let d := mayOperatorBarSkip X s i
  have h : ((mayOperatorBarDiagram X).map d).app (op ⦋q⦌) (s.obj 0).2 = (s.obj i).2 :=
    (s.map (homOfLE (Fin.zero_le i))).2
  let G := mayGradedE (selfEqDiscreteFixedSmash X)
  change G.grade _ _ (s.obj i).2 = _
  rw [← h]
  exact G.grade_act (PicardOverBase.base.map d) _ _

theorem mayOperatorBarGrade_restrict {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) :
    mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s) =
      mayOperatorBarGradeAt X s (θ.toOrderHom 0) := by
  let G := mayGradedE (selfEqDiscreteFixedSmash X)
  exact G.grade_map _ θ.op _

end StableAdams.EvenPicardSpectrum.MayRectification
