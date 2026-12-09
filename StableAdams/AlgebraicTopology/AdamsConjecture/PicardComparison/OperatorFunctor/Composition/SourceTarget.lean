module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedTuple
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseComposition
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.CompositeFiberRank
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

abbrev nativeMayCutSource {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :=
  let s₁ := (mayOperatorBar X).map θ.op s
  let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
  let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
  (push (C := CofSp) e.down.1 e.down.2).obj
    ((push (C := CofSp) d.down.1 d.down.2).obj (nativeMayChartedTuple X s))

abbrev nativeMayCutDirectSource {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :=
  let k := mayOperatorBarSkip X s ((α ≫ θ).toOrderHom 0)
  (push (C := CofSp) k.down.1 k.down.2).obj (nativeMayChartedTuple X s)

abbrev nativeMayCutTarget {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    SObj CofSp (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n :=
  nativeMayChartedTuple X ((mayOperatorBar X).map α.op ((mayOperatorBar X).map θ.op s))

abbrev nativeMayCutDirectTarget {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    SObj CofSp (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n :=
  nativeMayChartedTuple X ((mayOperatorBar X).map (α ≫ θ).op s)

set_option maxHeartbeats 750000 in
theorem nativeMayCutSource_eq {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    nativeMayCutSource X θ α s = nativeMayCutDirectSource X θ α s := by
  let s₁ := (mayOperatorBar X).map θ.op s
  let s₃ := (mayOperatorBar X).map (α ≫ θ).op s
  let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
  let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
  let k := mayOperatorBarSkip X s ((α ≫ θ).toOrderHom 0)
  have hb : k = d ≫ e := mayOperatorBarGrothArrowAt_comp_base X θ α s
  exact (congrArg (fun l : mayOperatorBarFirstTag X s ⟶ mayOperatorBarFirstTag X s₃ ↦
    ((pushCat.{0,1} CofSp).map l).toFunctor.obj (nativeMayChartedTuple X s)) hb).symm

set_option maxHeartbeats 750000 in
theorem nativeMayCutTarget_factors {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    (nativeMayCutDirectTarget X θ α s).X = (nativeMayCutTarget X θ α s).X :=
  funext fun j ↦
    congrArg (nativeChartedSlot X t) (nativeMayTwoStep_targetRank X θ α s j).symm

theorem nativeMayCutTarget_eq {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (α : ⦋t⦌ ⟶ ⦋r⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    nativeMayCutDirectTarget X θ α s = nativeMayCutTarget X θ α s :=
  congrArg (fun Y : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n →
      CofSp ↦ (⟨_, Fin.succ, Y⟩ : SObj CofSp _))
    (nativeMayCutTarget_factors X θ α s)

end StableAdams.EvenPicardSpectrum.MayRectification
