module

public import StableAdams.CategoryTheory.Monoidal.OperatorCategory.BlockOrder
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.CompositeFiberRank
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.Product
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedLevelSameParameter
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiberRestriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiberComp
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SequentialMappingCone.OperadicTensor
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem expand_cut_source {C : Type*} [Category C] {A B D E F Z : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (l : B ⟶ E) (f : E ⟶ F) (g : F ⟶ Z)
    (h : b ≫ c = l) : a ≫ l ≫ f ≫ g = a ≫ b ≫ c ≫ f ≫ g := by
  rw [← h, Category.assoc b]

set_option maxHeartbeats 750000 in
theorem nativePointedCut_composition {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let β := α ≫ θ
    let B := fun i : Fin (ULift.down (mayOperatorBarFirstTag X s₁)).n ↦
      fibL (fun k ↦ d.down.1 k.succ) i.succ
    let J := blkL e.down.1 j
    let L := fibL (fun k ↦ (mayOperatorBarSkip X s (β.toOrderHom 0)).down.1 k.succ) j.succ
    let A := fun k ↦ nativePowerCotensor X q (nativeMaySlotRank X s k)
    let H := StableAdams.SectionedFibrationClassification.blk (a₀ := 0) e.down.1 0 (slotOrderIso _ j)
    let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := 0) d.down.1 0 H
    let hw : act w (J.flatMap B) = L := (mayAct_blockOrder d.down.1 d.down.2 e.down.1 e.down.2 j).trans
      (nativeMayTwoStep_fiberList X θ α s j).symm
    nativeIndexedWord A w (J.flatMap B) ≫ eqToHom (congrArg (fun l ↦ orderedTensor (l.map A)) hw) ≫
        nativePointedFiber X β s j ≫
        eqToHom (congrArg (nativePowerCotensor X t) (nativeMayTwoStep_targetRank X θ α s j).symm) =
      indexedPointedFlat A B J ≫ indexedPointedMap (fun i ↦ nativePointedFiber X θ s i) J ≫
        nativePointedFiber X α s₁ j := by
  intro s₁ d e β B J L A H w hw
  let T := fun k ↦ nativePowerCotensor X t (nativeMaySlotRank X s k)
  let c := eqToHom (congrArg (nativePowerCotensor X t) (nativeMayTwoStep_targetRank X θ α s j).symm)
  let eL := (nativeMayTwoStep_fiberList X θ α s j).symm
  let a := eqToHom (congrArg (fun l ↦ orderedTensor (l.map A)) eL)
  let b := eqToHom (congrArg (fun l ↦ orderedTensor (l.map T)) eL)
  let v := a ≫ nativePointedFiber X β s j ≫ c
  let v' := b ≫ nativePointedFiberAtParameter X β β s j ≫ c
  let h' := mayAct_blockOrder d.down.1 d.down.2 e.down.1 e.down.2 j
  let U := ContinuousMap.const (simplexParameter t) (nativeMayActualSortLabel X θ α s j)
  have h₀ := nativePointedCut_sameParameter X θ α s j U
    (fun _ ↦ nativeMayActualSortLabel_action X θ α s j)
    (nativeMayActualSortLabel_product X θ α s j)
  have h₁ := nativePointedFiber_twoStep X θ α s j h' v v'
    (nativePointedFiber_direct_restriction X θ α s j) h₀
  let obj := fun l : List (Fin (ULift.down (mayOperatorBarFirstTag X s)).n) ↦
    orderedTensor (l.map A)
  have h₂ : eqToHom (congrArg obj h') ≫ a = eqToHom (congrArg obj hw) := eqToHom_trans _ _
  exact (expand_cut_source (C := PtSSet.{0}) (nativeIndexedWord A w (J.flatMap B))
    (eqToHom (congrArg obj h')) a (eqToHom (congrArg obj hw)) (nativePointedFiber X β s j) c h₂).trans h₁

end StableAdams.EvenPicardSpectrum.MayRectification
