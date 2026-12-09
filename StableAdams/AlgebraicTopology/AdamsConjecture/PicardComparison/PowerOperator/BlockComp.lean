module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.CotensorEvaluation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Indexed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.TupleActionComp
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.TupleFlatten
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.TuplePermutationWord
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointActionProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {ι κ : Type}

set_option maxHeartbeats 850000 in
theorem nativePointedBlockComp {q : ℕ} (r : ι → ℕ) (J : List κ) (B : κ → List ι) (w : List ℕ)
    (hl : (J.flatMap B).Nodup)
    (f : ∀ i, C(simplexParameter q, SM X (((B i).map r).sum)))
    (g : C(simplexParameter q, SM X ((J.map (fun i ↦ ((B i).map r).sum)).sum)))
    (v : C(simplexParameter q, SM X (((act w (J.flatMap B)).map r).sum)))
    (u : C(simplexParameter q, SM X ((J.map (fun i ↦ ((B i).map r).sum)).sum)))
    (e : ((act w (J.flatMap B)).map r).sum = (J.map (fun i ↦ ((B i).map r).sum)).sum)
    (hp : ∀ (t : simplexParameter q) (x : ∀ i, smallValue X (r i)),
      let b := fun i ↦ ((B i).map r).sum
      let y := fun i ↦ packedPowerValue (smallPointed X) r x true (B i)
      nativeSmallLabelAct X (J.map b).sum (u t) (packedPowerValue (smallPointed X) b y true J) =
        e ▸ packedPowerValue (smallPointed X) r x true (act w (J.flatMap B)))
    (hh : ∀ t : simplexParameter q,
      let m := (J.map (fun i ↦ ((B i).map r).sum)).sum
      let d : SM X m := mcast (P := selfEqDiscreteFixedSmash X) e (v t)
      let F : SM X m := orderedLabel (P := selfEqDiscreteFixedSmash X) (fun i ↦ f i t) J
      u t * d = F * g t) :
    let A := fun i ↦ nativePowerCotensor X q (r i)
    let b := fun i ↦ ((B i).map r).sum
    let l := J.flatMap B
    nativeIndexedWord A w l ≫ indexedNativePowerOperator X r (act w l) v ≫
        eqToHom (congrArg (nativePowerCotensor X q) e) =
      indexedPointedFlat A B J ≫ indexedPointedMap (fun i ↦ indexedNativePowerOperator X r (B i) (f i)) J ≫
        indexedNativePowerOperator X b J g := by
  intro A b l
  let L : SSet.{0} := Δ[q]
  let Y := smallPointed X
  let m := (J.map b).sum
  let H := fun i ↦ indexedNativePowerOperator X r (B i) (f i)
  let F := indexedNativePowerOperator X r (act w l) v
  let G := indexedNativePowerOperator X b J g
  let c := eqToHom (congrArg (nativePowerCotensor X q) e)
  apply indexedCotensor_hom_ext_packed A l hl
  intro U x t a
  let x' := fun j ↦ ((H j).app U).toFun (packedTensor A U x true (B j))
  change (evalAt U t).toFun ((c.app U).toFun ((F.app U).toFun
      (((nativeIndexedWord A w l).app U).toFun a))) =
    (evalAt U t).toFun ((G.app U).toFun
      (((indexedPointedMap H J).app U).toFun (((indexedPointedFlat A B J).app U).toFun a)))
  rw [nativeIndexedWord_packed, indexedPointedFlat_packed, indexedPointedMap_packed]
  cases t with
  | none =>
    let a := ((c.app U).toFun ((F.app U).toFun (packedTensor A U x true (act w l))))
    let b₀ := ((G.app U).toFun
      (packedTensor (fun i ↦ nativePowerCotensor X q (b i)) U x' true J))
    exact ((a.app U (𝟙 _)).map_point).trans ((b₀.app U (𝟙 _)).map_point).symm
  | some τ =>
    let θ : U.unop ⟶ ⦋q⦌ := SSet.stdSimplex.objEquiv.{0} τ
    have ht : SSet.stdSimplex.objEquiv.{0}.symm θ = τ := Equiv.symm_apply_apply _ _
    rw [← ht]
    apply nativeSimplexRead_injective Y U m
    funext z
    let t : (plus.obj L).obj U := some (SSet.stdSimplex.objEquiv.{0}.symm θ)
    let s := stdSimplex.map θ.toOrderHom z
    let y := fun i ↦ nativeSimplexRead Y U (r i) ((evalAt U t).toFun (x i)) z
    let a₁ := packedPowerValue Y r y true (act w l)
    let a₂ := fun i ↦ packedPowerValue Y r y true (B i)
    have hF := indexedNativePowerOperator_read X r (act w l) v U θ z x true
    have hG := indexedNativePowerOperator_read X b J g U θ z x' true
    have hx : (fun i ↦ nativeSimplexRead Y U (b i) ((evalAt U t).toFun (x' i)) z) =
        fun i ↦ nativeSmallLabelAct X (b i) (f i s) (a₂ i) :=
      funext fun i ↦ indexedNativePowerOperator_read X r (B i) (f i) U θ z x true
    have hcomp := nativeSmallLabelAct_sorted_comp X b (fun i ↦ f i s) J a₂ rfl
      (u s) (mcast (P := selfEqDiscreteFixedSmash X) e (v s)) (g s) (e ▸ a₁) (hp s y) (hh s)
    have hleft := nativePowerCotensorRetag_read Y q e U t
      ((F.app U).toFun (packedTensor A U x true (act w l))) z
    have hF' := congrArg (fun z : smallValue X ((act w l).map r).sum ↦
      Eq.ndrec (motive := smallValue X) z e) hF
    have hG' := congrArg (fun z : ∀ i, smallValue X (b i) ↦
      nativeSmallLabelAct X m (g s) (packedPowerValue Y b z true J)) hx
    exact hleft.trans (hF'.trans ((nativeSmallLabelAct_cast X e (v s) a₁).symm.trans
      (hcomp.trans (hG.trans hG').symm)))

end StableAdams.EvenPicardSpectrum.MayRectification
