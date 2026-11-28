module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedTuple
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseComposition
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMayTwoStep_fiberList {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let h := mayOperatorBarSkip X s ((α ≫ θ).toOrderHom 0)
    fibL (fun k ↦ h.down.1 k.succ) j.succ = fibL (fun k ↦ e.down.1 (d.down.1 k.succ)) j.succ := by
  intro s₁ d e h
  have he : h = d ≫ e := mayOperatorBarGrothArrowAt_comp_base X θ α s
  exact congrArg (fun a ↦ fibL (fun k ↦ a.down.1 k.succ) j.succ) he

theorem nativeMayTwoStep_targetRank {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    nativeMaySlotRank X ((mayOperatorBar X).map α.op ((mayOperatorBar X).map θ.op s)) j =
      nativeMaySlotRank X ((mayOperatorBar X).map (α ≫ θ).op s) j := by
  let s₁ := (mayOperatorBar X).map θ.op s
  let b := α.toOrderHom 0
  let k := θ.toOrderHom b
  let G := mayGradedE (selfEqDiscreteFixedSmash X)
  have h₁ : mayOperatorBarGradeAt X s₁ b = mayOperatorBarGradeAt X s k :=
    G.grade_map _ θ.op _
  have h₂ := (mayOperatorBarGrade_restrict X α s₁).trans
    (h₁.trans (mayOperatorBarGrade_restrict X (α ≫ θ) s).symm)
  exact congrArg (fun v : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec _ ↦ v.1 j.succ) h₂

end StableAdams.EvenPicardSpectrum.MayRectification
