module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ParameterChain
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

abbrev mayUnaryCategory := mayECatAt (selfEqDiscreteFixedSmash X) 1

def mayUnaryConstantSimplex (e : (mayUnaryCategory X).Mor) :
    (mayUnaryCategory X).singNerve _⦋1⦌ :=
  (TopCat.toSSetObjEquiv ((mayUnaryCategory X).internalNerve.obj (op ⦋1⦌)) (op ⦋1⦌)).symm
    (ContinuousMap.const _ (ComposableArrows.mk₁
      (⟨e, rfl, rfl⟩ : ((mayUnaryCategory X).src e : (mayUnaryCategory X).Obj) ⟶
        (mayUnaryCategory X).tgt e)))

def nativeMayUnaryBarEdge (e : (mayUnaryCategory X).Mor) : (mayOperatorBar X) _⦋1⦌ :=
  let z : OpRec.El (OpRec.ofFunctor (mayOperatorBarDiagram X)) 1 :=
    Functor.elementsMk _ (CoCart.pt 1) (mayUnaryConstantSimplex X e)
  ComposableArrows.mk₁ (𝟙 z)

theorem nativeMayUnaryBarParamChain (e : (mayUnaryCategory X).Mor)
    (i : Fin 2) (t : simplexParameter 1) :
    HEq (mayOperatorBarParamChain X (nativeMayUnaryBarEdge X e) i t)
      (ComposableArrows.mk₁ (C := (mayUnaryCategory X).Obj)
        (⟨e, rfl, rfl⟩ : ((mayUnaryCategory X).src e : (mayUnaryCategory X).Obj) ⟶
          (mayUnaryCategory X).tgt e)) := by
  fin_cases i <;>
  · refine heq_of_eq ?_
    refine (TopCat.toSSetObjEquivSet_apply_eq ((mayUnaryCategory X).internalNerve.obj (op ⦋1⦌))
      (op ⦋1⦌) (mayUnaryConstantSimplex X e) t).trans ?_
    exact ContinuousMap.congr_fun (Equiv.apply_symm_apply _ _) _

theorem nativeMayUnaryBarParamArrow (e : (mayUnaryCategory X).Mor) (t : simplexParameter 1) :
    mayOperatorBarParamArrow X (nativeMayUnaryBarEdge X e) 1 0 1 (by decide) t = e := by
  change KArrowCat.arr (mayOperatorBarParamChain X (nativeMayUnaryBarEdge X e) 1 t) 0 1 (by decide) = e
  rw [eq_of_heq (nativeMayUnaryBarParamChain X e 1 t)]
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
