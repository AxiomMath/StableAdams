module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.CotensorAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]
variable {ι : Type}

def indexedNativePowerFold (r : ι → ℕ) (l : List ι) :
    orderedTensor (l.map (fun i ↦ maySingularPower (smallPointed X) (r i))) ⟶
      maySingularPower (smallPointed X) (l.map r).sum :=
  eqToHom (congrArg orderedTensor (maySingularPower_map_map (smallPointed X) r l).symm) ≫
    maySingularPowerFold (smallPointed X) (l.map r)

def indexedNativePowerOperator {q : ℕ} (r : ι → ℕ) (l : List ι)
    (g : C(simplexParameter q, SM X (l.map r).sum)) :
    orderedTensor (l.map (fun i ↦ ptCotensor (Δ[q] : SSet.{0})
      (maySingularPower (smallPointed X) (r i)))) ⟶
      ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) (l.map r).sum) :=
  indexedOrderedAction (fun i ↦ maySingularPower (smallPointed X) (r i)) l
    (smashMap (𝟙 _) (indexedNativePowerFold X r l) ≫ maySingularPowerFamily X g)

theorem indexedNativePowerOperator_read {q : ℕ} (r : ι → ℕ) (l : List ι)
    (g : C(simplexParameter q, SM X (l.map r).sum)) (U : SimplexCategoryᵒᵖ) (θ : U.unop ⟶ ⦋q⦌)
    (z : simplexParameter U.unop.len)
    (x : ∀ i, (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) (r i))).obj U)
    (b : Bool) :
    let Y := smallPointed X
    let A := fun i ↦ maySingularPower Y (r i)
    let t := some (SSet.stdSimplex.objEquiv.{0}.symm θ)
    nativeSimplexRead Y U (l.map r).sum
      (((((indexedNativePowerOperator X r l g).app U).toFun
        (packedTensor (fun i ↦ ptCotensor (Δ[q] : SSet.{0}) (A i)) U x b l)).app U (𝟙 _)).toFun t) z =
      nativeSmallLabelAct X (l.map r).sum (g (stdSimplex.map θ.toOrderHom z))
        (packedPowerValue Y r (fun i ↦ nativeSimplexRead Y U (r i) ((evalAt U t).toFun (x i)) z) b l) := by
  intro Y A t
  let F := smashMap (𝟙 _) (indexedNativePowerFold X r l) ≫ maySingularPowerFamily X g
  let a := fun i ↦ (evalAt U t).toFun (x i)
  let v := packedTensor A U a b l
  let c := eqToHom (congrArg orderedTensor (maySingularPower_map_map Y r l).symm)
  let y := (c.app U).toFun v
  have ht := indexedOrderedAction_eval_packed A l F U t x b
  refine (congrArg (fun w ↦ nativeSimplexRead Y U (l.map r).sum w z) ht).trans ?_
  change nativeSimplexRead Y U (l.map r).sum
    (((maySingularPowerFamily X g).app U).toFun
      (PointedSmash.mk t (((maySingularPowerFold Y (l.map r)).app U).toFun y))) z = _
  refine (maySingularPowerFamily_read X g U θ _ z).trans ?_
  have hre := (maySingularPowerFold_read Y U z (l.map r) y).trans
    (nativeReadOrdered_packed Y r U z a b l)
  exact congrArg (nativeSmallLabelAct X (l.map r).sum (g (stdSimplex.map θ.toOrderHom z))) hre

end StableAdams.EvenPicardSpectrum.MayRectification
