module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.ParameterChainNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

theorem mayOperatorBarSkip_restrict {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (r + 1)) :
    mayOperatorBarSkip X ((mayOperatorBar X).map θ.op s) i =
      mayOperatorBarAdvance X s (θ.toOrderHom.monotone (Fin.zero_le i)) := by
  rfl

variable [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem mayOperatorBarGrothArrowAt_comp_base {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌) :
    (mayOperatorBarGrothArrowAt X (α ≫ θ) s).base =
      (mayOperatorBarGrothArrowAt X θ s).base ≫ (mayOperatorBarGrothArrowAt X α ((mayOperatorBar X).map θ.op s)).base := by
  let j := α.toOrderHom 0
  change mayOperatorBarSkip X s (θ.toOrderHom j) =
    mayOperatorBarSkip X s (θ.toOrderHom 0) ≫ mayOperatorBarSkip X ((mayOperatorBar X).map θ.op s) j
  exact mayOperatorBarAdvance_comp X s (Fin.zero_le (θ.toOrderHom 0)) (θ.toOrderHom.monotone (Fin.zero_le j))

end StableAdams.EvenPicardSpectrum.MayRectification
