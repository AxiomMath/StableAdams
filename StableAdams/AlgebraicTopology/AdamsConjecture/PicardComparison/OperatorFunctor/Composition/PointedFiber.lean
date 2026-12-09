module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.ChartedTuple
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.CotensorEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Indexed
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativePointedFiber {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    let A := fun k ↦ nativePowerCotensor X q (nativeMaySlotRank X s k)
    orderedTensor (l.map A) ⟶ nativePowerCotensor X r (nativeMaySlotRank X ((mayOperatorBar X).map θ.op s) j) := by
  intro d l A
  let is := mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j
  let γ : C(simplexParameter q, SM X is.sum) :=
    (mayOperatorBarFiberRanks_sum X s (θ.toOrderHom 0) j).symm ▸ mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j
  exact indexedNativePowerOperator X (nativeMaySlotRank X s) l γ ≫
    cotensorRestriction (SSet.stdSimplex.{0}.map θ) (maySingularPower (smallPointed X) is.sum) ≫
    eqToHom (congrArg (nativePowerCotensor X r) (mayOperatorBarFiberRank_target X θ s j))

end StableAdams.EvenPicardSpectrum.MayRectification
