module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {C : Type u} [Category.{v} C]

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem mayOperatorBarGrothArrowAt_target_cast {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    {s t : (mayOperatorBar X) _⦋q⦌} (h : s = t) :
    eqToHom (congrArg (mayOperatorBarGrothObjAt X (q := q)) h) ≫ mayOperatorBarGrothArrowAt X θ t =
      mayOperatorBarGrothArrowAt X θ s ≫
        eqToHom (congrArg (mayOperatorBarGrothObjAt X (q := r)) (congrArg ((mayOperatorBar X).map θ.op) h)) := by
  subst t
  simp

end StableAdams.EvenPicardSpectrum.MayRectification
