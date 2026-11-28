module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.TagAtVertex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

abbrev mayOperatorBarCategory {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) :=
  mayECatAt (selfEqDiscreteFixedSmash X) (ULift.down (mayOperatorBarTagAt X s i)).n

def mayOperatorBarParamChain {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (q + 1)) :
    C(simplexParameter q, (mayOperatorBarCategory X s i).Level q) :=
  TopCat.toSSetObjEquivSet ((mayOperatorBarCategory X s i).internalNerve.obj (op ⦋q⦌))
    (op ⦋q⦌) (s.obj i).2

def mayOperatorBarParamObject {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i a : Fin (q + 1)) : C(simplexParameter q, (mayOperatorBarCategory X s i).Ob) :=
  ⟨fun t ↦ (mayOperatorBarParamChain X s i t).obj a,
    (KArrowCat.continuous_obj a).comp (mayOperatorBarParamChain X s i).continuous⟩

def mayOperatorBarParamArrow {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i a b : Fin (q + 1)) (h : a ≤ b) : C(simplexParameter q, (mayOperatorBarCategory X s i).Mor) :=
  ⟨fun t ↦ KArrowCat.arr (mayOperatorBarParamChain X s i t) a b h,
    (KArrowCat.continuous_arr ((b : ℕ) - a) a b h (by omega)).comp
      (mayOperatorBarParamChain X s i).continuous⟩

theorem mayOperatorBarParamObject_grade {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i a : Fin (q + 1)) (t : simplexParameter q) :
    objGrade (rankE (selfEqDiscreteFixedSmash X) (ULift.down (mayOperatorBarTagAt X s i)).n
      (mayOperatorBarParamObject X s i a t)) = mayOperatorBarGradeAt X s i :=
  congrArg objGrade (gRank_simplex (C := mayOperatorBarCategory X s i)
    continuous_rankE (rank_arrE _ _) (s.obj i).2 t a)

end StableAdams.EvenPicardSpectrum.MayRectification
