module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ParameterChain
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Label.Transported
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

abbrev mayOperatorBarEnrCategory {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) :=
  enrK (selfEqDiscreteFixedSmash X) (toNG (mayOperatorBarGradeAt X s i))

def mayOperatorBarEnrChain {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) :
    C(simplexParameter q, (mayOperatorBarEnrCategory X s i).Level q) :=
  ⟨fun t ↦ toEnrLevel (mayOperatorBarParamChain X s i t)
      (fun a ↦ mayOperatorBarParamObject_grade X s i a t),
    continuous_of_ulift (continuous_toEnrLevel
      ((mayOperatorBarParamChain X s i).continuous.comp continuous_uliftDown)
      (fun t a ↦ mayOperatorBarParamObject_grade X s i a t.down))⟩

def mayOperatorBarLabel {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i a b : Fin (q + 1)) (hab : a ≤ b)
    (S : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s 0)).n + 1)) 0)
    (T : RigidSubset (Fin ((ULift.down (mayOperatorBarTagAt X s i)).n + 1)) 0)
    (h : mu (toNG (mayOperatorBarGradeAt X s 0)) S = mu (toNG (mayOperatorBarGradeAt X s i)) T) :
    C(simplexParameter q, SM X (mu (toNG (mayOperatorBarGradeAt X s i)) T)) :=
  ⟨fun t ↦ transportedLabel S T h ((mayOperatorBarEnrChain X s 0 t).obj a)
      (KArrowCat.arr (mayOperatorBarEnrChain X s i t) a b hab),
    continuous_of_ulift (continuous_transportedLabel S T h
      ((KArrowCat.continuous_obj a).comp
        ((mayOperatorBarEnrChain X s 0).continuous.comp continuous_uliftDown))
      ((KArrowCat.continuous_arr ((b : ℕ) - a) a b hab (by omega)).comp
        ((mayOperatorBarEnrChain X s i).continuous.comp continuous_uliftDown)))⟩

end StableAdams.EvenPicardSpectrum.MayRectification
