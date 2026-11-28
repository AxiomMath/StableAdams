module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Restriction
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Indexed
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.TupleFlatten
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.CotensorEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {ι : Type}

set_option maxHeartbeats 600000 in
theorem indexedNativePowerOperator_parameter {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (rank : ι → ℕ) (l : List ι) (hl : l.Nodup)
    (g : C(simplexParameter q, SM X (l.map rank).sum)) :
    let A := fun n ↦ maySingularPower (smallPointed X) n
    let f := SSet.stdSimplex.{0}.map θ
    let gθ : C(simplexParameter r, SM X (l.map rank).sum) := g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩
    indexedNativePowerOperator X rank l g ≫ cotensorRestriction f (A (l.map rank).sum) =
      indexedPointedMap (fun i ↦ cotensorRestriction f (A (rank i))) l ≫
        indexedNativePowerOperator X rank l gθ := by
  intro A f gθ
  let src := fun i ↦ nativePowerCotensor X q (rank i)
  let F := indexedNativePowerOperator X rank l g
  let G := indexedNativePowerOperator X rank l gθ
  let ρ := fun i ↦ cotensorRestriction f (A (rank i))
  let m := (l.map rank).sum
  apply indexedCotensor_hom_ext_packed src l hl
  intro U x t a
  change (evalAt U t).toFun (((cotensorRestriction f (A m)).app U).toFun ((F.app U).toFun a)) =
    (evalAt U t).toFun ((G.app U).toFun (((indexedPointedMap ρ l).app U).toFun a))
  rw [nativePowerCotensorRestriction_apply, indexedPointedMap_packed]
  cases t with
  | none =>
    let a' := ((F.app U).toFun a)
    let b' := ((G.app U).toFun
      (packedTensor (fun i ↦ nativePowerCotensor X r (rank i)) U (fun i ↦ ((ρ i).app U).toFun (x i)) true l))
    exact ((a'.app U (𝟙 _)).map_point).trans ((b'.app U (𝟙 _)).map_point).symm
  | some τ =>
    let α : U.unop ⟶ ⦋r⦌ := SSet.stdSimplex.objEquiv.{0} τ
    let y := fun i ↦ ((ρ i).app U).toFun (x i)
    let t' : (plus.obj (Δ[q] : SSet.{0})).obj U := some (SSet.stdSimplex.objEquiv.{0}.symm (α ≫ θ))
    let t : (plus.obj (Δ[r] : SSet.{0})).obj U := some (SSet.stdSimplex.objEquiv.{0}.symm α)
    have ht : SSet.stdSimplex.objEquiv.{0}.symm α = τ := Equiv.symm_apply_apply _ _
    have ht' : (SSet.stdSimplex.{0}.map θ).app U τ =
        SSet.stdSimplex.objEquiv.{0}.symm (α ≫ θ) := by
      rw [SSet.stdSimplex.objEquiv_symm_comp, ht]
    have ht'' : ((plus.map f).app U).toFun t = t' :=
      congrArg some ((congrArg ((SSet.stdSimplex.{0}.map θ).app U) ht).trans ht')
    have he (i : ι) : (evalAt U t).toFun (y i) = (evalAt U t').toFun (x i) :=
      (nativePowerCotensorRestriction_apply f U t (x i)).trans
        (congrArg (fun z ↦ (evalAt U z).toFun (x i)) ht'')
    change (evalAt U (some ((SSet.stdSimplex.{0}.map θ).app U τ))).toFun ((F.app U).toFun a) =
      (evalAt U (some τ)).toFun ((G.app U).toFun
        (packedTensor (fun i ↦ nativePowerCotensor X r (rank i)) U y true l))
    rw [ht', ← ht]
    apply nativeSimplexRead_injective (smallPointed X) U m
    funext z
    have hF := indexedNativePowerOperator_read X rank l g U (α ≫ θ) z x true
    have hG := indexedNativePowerOperator_read X rank l gθ U α z y true
    have hz : g (stdSimplex.map (α ≫ θ).toOrderHom z) = gθ (stdSimplex.map α.toOrderHom z) :=
      congrArg g (stdSimplex.map_comp_apply α.toOrderHom θ.toOrderHom z).symm
    have h := funext fun i ↦ congrArg
      (fun b ↦ nativeSimplexRead (smallPointed X) U (rank i) b z) (he i)
    have hm := congrArg₂ (fun k b ↦ nativeSmallLabelAct X m k
      (packedPowerValue (smallPointed X) rank b true l)) hz h.symm
    exact hF.trans (hm.trans hG.symm)

end StableAdams.EvenPicardSpectrum.MayRectification
