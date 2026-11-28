module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.SourceTarget
public import StableAdams.CategoryTheory.Monoidal.OperatorCategory.EqToHom
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedFiberComp
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.SpectrumLevel
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem paste_charted_slot {C : Type*} [Category C] {A B D E H Z P Q R : C}
    (l : A ⟶ B) (v : B ⟶ D) (i : D ⟶ E) (j : E ⟶ Z) (c : D ⟶ H) (u : H ⟶ Z)
    (a : A ⟶ P) (b : P ⟶ Q) (d : Q ⟶ R) (f : R ⟶ H) (g : A ⟶ Z)
    (hi : i ≫ j = c ≫ u) (hc : l ≫ v ≫ c = a ≫ b ≫ d ≫ f)
    (hg : g = a ≫ b ≫ d ≫ f ≫ u) : l ≫ (v ≫ i) ≫ j = g := by
  rw [Category.assoc v, hi]
  calc
    _ = (l ≫ v ≫ c) ≫ u := by simp only [Category.assoc]
    _ = _ := (congrArg (· ≫ u) hc).trans (by simpa only [Category.assoc] using hg.symm)

set_option maxHeartbeats 750000 in
theorem nativeMayChartedCut_slot {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let E := push (C := CofSp) e.down.1 e.down.2
    eqToHom (congrArg (sumSlotObj j) (nativeMayCutSource_eq X θ α s)) ≫
      nativeMayChartedRetag X (α ≫ θ) s j ≫
      eqToHom (congrArg (sumSlotObj j) (nativeMayCutTarget_eq X θ α s)) =
    (E.map (nativeMayChartedRetag X θ s) ≫ nativeMayChartedRetag X α s₁) j := by
  let β := α ≫ θ
  let B := nativeMayCutTarget X θ α s
  let B' := nativeMayCutDirectTarget X θ α s
  have h₁ := nativeMaySpectrumCut_composition X θ α s j
  have h₂ := nativeMayChartedCompFiber X θ α s j
  have h₃ := singletonSlot_inv_transport (nativeMayCutTarget_factors X θ α s) j
  let u := (sgl B.X j).inv
  let v := (sgl B'.X j).inv
  let c := eqToHom (congrArg (nativeChartedSlot X t) (nativeMayTwoStep_targetRank X θ α s j).symm)
  have hc : v ≫ eqToHom (congrArg (sumSlotObj j) (nativeMayCutTarget_eq X θ α s)) = c ≫ u := h₃
  exact paste_charted_slot (C := CofSp)
    (eqToHom (congrArg (sumSlotObj j) (nativeMayCutSource_eq X θ α s)))
    (nativeMayChartedFiber X β s j) v
    (eqToHom (congrArg (sumSlotObj j) (nativeMayCutTarget_eq X θ α s))) c u
    _ _ _ _ _ hc h₁ h₂

end StableAdams.EvenPicardSpectrum.MayRectification
