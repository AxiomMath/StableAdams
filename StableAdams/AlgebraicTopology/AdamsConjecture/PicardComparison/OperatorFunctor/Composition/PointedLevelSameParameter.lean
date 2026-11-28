module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiberParameter
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.CompositeFiberRank
public import StableAdams.CategoryTheory.Monoidal.OperatorCategory.BlockOrder
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.BlockCompTargetCast
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem paste_cut_transports {C : Type*} [Category C] {A B D E F F' Z : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ Z)
    (l : B ⟶ E) (g : E ⟶ F') (k : F' ⟶ Z) (v : A ⟶ Z)
    (h₁ : b ≫ c = l) (h₂ : d ≫ e = g ≫ k) (h₃ : a ≫ l ≫ g ≫ k = v) :
    a ≫ b ≫ c ≫ d ≫ e = v := by
  rw [h₂, ← Category.assoc b, h₁, h₃]

set_option maxHeartbeats 750000 in
theorem nativePointedCut_sameParameter {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let s₂ := (mayOperatorBar X).map α.op s₁
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let β := α ≫ θ
    let B := fun i : Fin (ULift.down (mayOperatorBarFirstTag X s₁)).n ↦
      fibL (fun k ↦ d.down.1 k.succ) i.succ
    let J := blkL e.down.1 j
    let L := fibL (fun k ↦ (mayOperatorBarSkip X s (β.toOrderHom 0)).down.1 k.succ) j.succ
    let L' := fibL (fun k ↦ e.down.1 (d.down.1 k.succ)) j.succ
    let R := nativeMaySlotRank X s
    let S := nativeMaySlotRank X s₁
    let A := fun i ↦ nativePowerCotensor X t (R i)
    let F := fun i ↦ nativeMayLabelAtParameter X β s (θ.toOrderHom 0) i
    let G : C(simplexParameter t, SM X (J.map S).sum) :=
      nativeMayLabelAtParameter X α s₁ (α.toOrderHom 0) j
    let V := nativeMayLabelAtParameter X β s (β.toOrderHom 0) j
    let H := StableAdams.SectionedFibrationClassification.blk (a₀ := 0) e.down.1 0 (StableAdams.SequentialMappingCone.OperadicTensor.slotOrderIso _ j)
    let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := 0) d.down.1 0 H
    let hw := mayAct_blockOrder d.down.1 d.down.2 e.down.1 e.down.2 j
    let hc := nativeMayTwoStep_fiberList X θ α s j
    let hs : ∀ i, ((B i).map R).sum = S i := fun i ↦ mayOperatorBarFiberRank_target X θ s i
    let hm : (L.map R).sum = (J.map S).sum :=
      ((mayOperatorBarFiberRank_target X β s j).trans (nativeMayTwoStep_targetRank X θ α s j).symm).trans
        (mayOperatorBarFiberRank_target X α s₁ j).symm
    ∀ (U : C(simplexParameter t, SM X (J.map S).sum)),
      (∀ z (x : ∀ i, smallValue X (R i)),
        let y : ∀ i, smallValue X (S i) := fun i ↦
          hs i ▸ packedPowerValue (smallPointed X) R x true (B i)
        nativeSmallLabelAct X (J.map S).sum (U z) (packedPowerValue (smallPointed X) S y true J) =
          hm ▸ packedPowerValue (smallPointed X) R x true L) →
      (∀ z : simplexParameter t,
        let P := selfEqDiscreteFixedSmash X
        let mul (a b : P.M (J.map S).sum) : P.M (J.map S).sum := a * b
        mul (U z) (mcast (P := P) hm (V z)) =
          mul (orderedLabel (P := P) (r := S) (fun i ↦ mcast (P := P) (hs i) (F i z)) J) (G z)) →
      nativeIndexedWord A w (J.flatMap B) ≫ eqToHom (congrArg (fun l ↦ orderedTensor (l.map A)) hw) ≫
          eqToHom (congrArg (fun l ↦ orderedTensor (l.map A)) hc.symm) ≫
          nativePointedFiberAtParameter X β β s j ≫
          eqToHom (congrArg (nativePowerCotensor X t) (nativeMayTwoStep_targetRank X θ α s j).symm) =
        indexedPointedFlat A B J ≫
          indexedPointedMap (fun i ↦ nativePointedFiberAtParameter X θ β s i) J ≫
          nativePointedFiberAtParameter X α α s₁ j := by
  intro s₁ s₂ d e β B J L L' R S A F G V H w hw hc hs hm U hp hh
  have hl : (J.flatMap B).Nodup := nodup_flat _ _ (nodup_blkL e.down.1 j)
  let T := fun l : List (Fin (ULift.down (mayOperatorBarFirstTag X s)).n) ↦
    orderedTensor (l.map A)
  have hcast : eqToHom (congrArg T hw) ≫ eqToHom (congrArg T hc.symm) =
      eqToHom (congrArg T (hw.trans hc.symm)) := eqToHom_trans _ _
  have hV := nativePointedFiberAtParameter_retag X β β s j
    (nativeMayTwoStep_targetRank X θ α s j).symm
  have hd := nativePointedBlockFinalTarget X R S J B w hl hs F G (hw.trans hc.symm) V U hm
    ((mayOperatorBarFiberRank_target X β s j).trans (nativeMayTwoStep_targetRank X θ α s j).symm)
    (mayOperatorBarFiberRank_target X α s₁ j) hp hh
  exact paste_cut_transports (C := PtSSet.{0}) (nativeIndexedWord A w (J.flatMap B))
    (eqToHom (congrArg T hw)) (eqToHom (congrArg T hc.symm))
    (nativePointedFiberAtParameter X β β s j)
    (eqToHom (congrArg (nativePowerCotensor X t) (nativeMayTwoStep_targetRank X θ α s j).symm))
    _ _ _ _ hcast hV hd

end StableAdams.EvenPicardSpectrum.MayRectification
