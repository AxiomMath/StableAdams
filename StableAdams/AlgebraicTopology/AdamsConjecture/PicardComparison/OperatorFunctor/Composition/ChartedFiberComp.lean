module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedTuple
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.PushforwardBlock
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem block_projection_comp {C : Type*} [Category C] {A B D E F G : C}
    (p : A ⟶ B) (b : B ⟶ D) (m : D ⟶ E) (u : A ⟶ E)
    (f : E ⟶ F) (c : F ⟶ G) (h : u = p ≫ b ≫ m) :
    u ≫ f ≫ c = p ≫ b ≫ m ≫ f ≫ c := by
  rw [h]
  simp only [Category.assoc]

set_option maxHeartbeats 400000 in
theorem nativeMayChartedCompFiber {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X ((mayOperatorBar X).map θ.op s) (α.toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let s₂ := (mayOperatorBar X).map α.op s₁
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let U := (push d.down.1 d.down.2).obj (nativeMayChartedTuple X s)
    let J := blkL e.down.1 j
    let B := fun k : Fin (ULift.down (mayOperatorBarFirstTag X s₁)).n ↦ fibL U.π k.succ
    ((push e.down.1 e.down.2).map (nativeMayChartedRetag X θ s) ≫ nativeMayChartedRetag X α s₁) j =
      permMap U.X (perm_blk U.π e.down.1 e.down.2 j).symm ≫
        (flatIso U.X B J).hom ≫ mapFam (nativeMayChartedFiber X θ s) J ≫
        nativeMayChartedFiber X α s₁ j ≫ (sgl (nativeMayChartedTuple X s₂).X j).inv := by
  intro s₁ s₂ d e U J B
  let C := nativeMayChartedTuple X s₁
  let H := nativeMayChartedFiber X θ s
  let f := nativeMayChartedFiber X α s₁ j
  let c := (sgl (nativeMayChartedTuple X s₂).X j).inv
  let P := permMap U.X (perm_blk U.π e.down.1 e.down.2 j).symm
  let b := (flatIso U.X B J).hom
  let m := mapFam H J
  have h : (push e.down.1 e.down.2).map (nativeMayChartedRetag X θ s) j = P ≫ b ≫ m :=
    receiverPushBlock_stripped U C.X H e.down.1 e.down.2 j
  exact block_projection_comp (C := CofSp) P b m _ f c h

end StableAdams.EvenPicardSpectrum.MayRectification
