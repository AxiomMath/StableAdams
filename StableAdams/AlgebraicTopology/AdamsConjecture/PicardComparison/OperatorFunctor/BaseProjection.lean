module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.PrependVertex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem mayOperatorBarGrothObj_base (s : simplexCategoryOf (mayOperatorBar X)) :
    (mayOperatorBarGrothObj X s).base = (firstTag (mayOperatorBarTag X)).obj s := by
  let z : (mayOperatorBar X) _⦋s.objDown.1.unop.len⦌ := s.objDown.2
  have hs : s = mayOperatorBarSimplex X z := by
    cases s
    rfl
  exact (mayOperatorBarTag_at_first X z).symm.trans (congrArg (firstTag (mayOperatorBarTag X)).obj hs.symm)

private theorem grothArrow_eqToHom_base {B : Type*} [Category B] {F : B ⥤ Cat}
    {a b c : Grothendieck F} (e : a ⟶ b) (h : b = c) :
    Arrow.mk ((e ≫ eqToHom h : a ⟶ c).base) = Arrow.mk e.base := by
  subst c
  simp

theorem mayOperatorBarGrothArrow_base {s t : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t) :
    Arrow.mk (mayOperatorBarGrothArrow X f).base = Arrow.mk ((firstTag (mayOperatorBarTag X)).map f) := by
  refine (grothArrow_eqToHom_base _ _).trans ?_
  exact (firstTag_arrow (mayOperatorBarTag X) f).symm

end StableAdams.EvenPicardSpectrum.MayRectification
