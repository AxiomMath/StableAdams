module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiber
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LaxConeAlgebra
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

abbrev labelledSpectrumTotal := Grothendieck (pushCat.{0, 1} CofSp)

def mayOperatorBarGrothObjAt {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) : labelledSpectrumTotal :=
  ⟨mayOperatorBarFirstTag X s, mayOperatorBarTuple X s⟩

def mayOperatorBarGrothObj (s : simplexCategoryOf (mayOperatorBar X)) : labelledSpectrumTotal :=
  mayOperatorBarGrothObjAt X (q := s.objDown.1.unop.len) s.objDown.2

def mayOperatorBarGrothArrowAt {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) :
    mayOperatorBarGrothObjAt X s ⟶ mayOperatorBarGrothObjAt X ((mayOperatorBar X).map θ.op s) :=
  ⟨mayOperatorBarSkip X s (θ.toOrderHom 0), mayOperatorBarRetaggedArrow X θ s⟩

def mayOperatorBarGrothArrow {s t : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t) :
    mayOperatorBarGrothObj X s ⟶ mayOperatorBarGrothObj X t := by
  have h : (mayOperatorBar X).map f.down.hom s.objDown.2 = t.objDown.2 := f.down.map_val
  exact mayOperatorBarGrothArrowAt X f.down.hom.unop s.objDown.2 ≫
    eqToHom (congrArg (mayOperatorBarGrothObjAt X (q := t.objDown.1.unop.len)) h)

end StableAdams.EvenPicardSpectrum.MayRectification
