module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedArrow
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedSlot
import StableAdams.CategoryTheory.Grothendieck.CompositeOfBaseAndFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseComposition
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

set_option maxHeartbeats 750000 in
private theorem nativeMayChartedFiber_comp_heq {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let E := push (C := CofSp) e.down.1 e.down.2
    HEq (nativeMayChartedRetag X (α ≫ θ) s)
      (E.map (nativeMayChartedRetag X θ s) ≫ nativeMayChartedRetag X α s₁) := by
  let s₁ := (mayOperatorBar X).map θ.op s
  let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
  let E := push (C := CofSp) e.down.1 e.down.2
  let f := nativeMayChartedRetag X (α ≫ θ) s
  let g := E.map (nativeMayChartedRetag X θ s) ≫ nativeMayChartedRetag X α s₁
  let a := nativeMayCutSource_eq X θ α s
  let b := nativeMayCutTarget_eq X θ α s
  exact sumSlot_heq_of_transport a b f g
    (sumSlot_transport a b f g (nativeMayChartedCut_slot X θ α s))

set_option maxHeartbeats 750000 in
theorem nativeMayChartedArrow_comp {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌) :
    ∃ e, nativeMayChartedArrowAt X (α ≫ θ) s =
      nativeMayChartedArrowAt X θ s ≫ nativeMayChartedArrowAt X α ((mayOperatorBar X).map θ.op s) ≫ eqToHom e := by
  let β := α ≫ θ
  let s₁ := (mayOperatorBar X).map θ.op s
  let s₂ := (mayOperatorBar X).map α.op s₁
  let s₃ := (mayOperatorBar X).map β.op s
  have ht : s₂ = s₃ := by
    dsimp only [s₂, s₃, β, s₁]
    rw [op_comp, Functor.map_comp] <;> rfl
  let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
  let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
  let k := mayOperatorBarSkip X s (β.toOrderHom 0)
  have hb : k = d ≫ e := mayOperatorBarGrothArrowAt_comp_base X θ α s
  let H := congrArg (nativeMayChartedObjAt X (q := t)) ht
  exact ⟨H, groth_comp_from_transport _ _ _ H (heq_of_eq hb) (nativeMayChartedFiber_comp_heq X θ α s)⟩

theorem nativeMayGrothLaws (X : PtSSet.{1})
    [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] :
    MayOperatorBarGrothLaws X :=
  nativeMayGrothLaws_of_operator X (nativeMayOperatorComp_of_charted X (nativeMayChartedArrow_comp X))

end StableAdams.EvenPicardSpectrum.MayRectification
