module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiberParameter
public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.OrderedFiber
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.BlockComposite
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

set_option maxHeartbeats 700000 in
theorem nativePointedFiber_twoStep {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X ((mayOperatorBar X).map θ.op s) (α.toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let d' := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let B := fun i : Fin (ULift.down (mayOperatorBarFirstTag X s₁)).n ↦
      fibL (fun k ↦ d.down.1 k.succ) i.succ
    let J := fibL (fun k ↦ d'.down.1 k.succ) j.succ
    let β := α ≫ θ
    let w := StableAdams.SectionedFibrationClassification.sortWord (a₀ := (0 : Fin ((ULift.down (mayOperatorBarFirstTag X s)).n + 1)))
      d.down.1 0 (StableAdams.SectionedFibrationClassification.blk (a₀ := (0 : Fin ((ULift.down (mayOperatorBarFirstTag X s₁)).n + 1)))
        d'.down.1 0 (StableAdams.SequentialMappingCone.OperadicTensor.slotOrderIso _ j))
    let l := J.flatMap B
    let l' := fibL (fun k ↦ d'.down.1 (d.down.1 k.succ)) j.succ
    let A := fun k ↦ nativePowerCotensor X q (nativeMaySlotRank X s k)
    let T := fun k ↦ nativePowerCotensor X t (nativeMaySlotRank X s k)
    ∀ (hw : act w l = l')
      (v : orderedTensor (l'.map A) ⟶ nativePowerCotensor X t (nativeMaySlotRank X ((mayOperatorBar X).map α.op s₁) j))
      (v' : orderedTensor (l'.map T) ⟶ nativePowerCotensor X t (nativeMaySlotRank X ((mayOperatorBar X).map α.op s₁) j)),
      let W := fun k ↦ cotensorRestriction (SSet.stdSimplex.{0}.map β)
        (maySingularPower (smallPointed X) (nativeMaySlotRank X s k))
      v = indexedPointedMap W l' ≫ v' →
      (nativeIndexedWord T w l ≫ eqToHom (congrArg (fun L ↦ orderedTensor (L.map T)) hw) ≫ v' =
        indexedPointedFlat T B J ≫
          indexedPointedMap (fun i ↦ nativePointedFiberAtParameter X θ β s i) J ≫
          nativePointedFiberAtParameter X α α s₁ j) →
      nativeIndexedWord A w l ≫ eqToHom (congrArg (fun L ↦ orderedTensor (L.map A)) hw) ≫ v =
        indexedPointedFlat A B J ≫
          indexedPointedMap (fun i ↦ nativePointedFiber X θ s i) J ≫ nativePointedFiber X α s₁ j := by
  intro s₁ d d' B J β w l l' A T hw v v' W hv h
  let R := fun i ↦ nativePowerCotensor X r (nativeMaySlotRank X s₁ i)
  let S := fun i ↦ nativePowerCotensor X t (nativeMaySlotRank X s₁ i)
  let f := fun i ↦ nativePointedFiber X θ s i
  let f' := fun i ↦ nativePointedFiberAtParameter X θ β s i
  let g := nativePointedFiberAtParameter X α α s₁ j
  let G := fun i ↦ cotensorRestriction (SSet.stdSimplex.{0}.map α)
    (maySingularPower (smallPointed X) (nativeMaySlotRank X s₁ i))
  have hJ : J.Nodup := nodup_fibL _ _
  have hL : l.Nodup := by
    change ((blkL d'.down.1 j).flatMap B).Nodup
    exact nodup_flat _ _ (nodup_blkL d'.down.1 j)
  have hf : ∀ i, f i ≫ G i = indexedPointedMap W (B i) ≫ f' i :=
    nativePointedFiber_secondary_parameter X θ α s
  have hg : nativePointedFiber X α s₁ j = indexedPointedMap G J ≫ g :=
    nativePointedFiber_primary_parameter X α s₁ j
  rw [hg]
  exact pointedMixedBlockComp_cast (R := R) (S := S) B J w hL hJ W G f f' hw v v' g hv hf h

end StableAdams.EvenPicardSpectrum.MayRectification
