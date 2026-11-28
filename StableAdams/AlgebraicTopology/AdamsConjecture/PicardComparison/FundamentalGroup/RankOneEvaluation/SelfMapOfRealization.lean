module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.SingularFamily
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

def nativeConstantLabelAtPoint {n : ℕ} (a : SM X (n + 1)) :
    commonRealPointed X n ⟶ commonRealPointed X n :=
  ⟨(commonEvalLabelFamily X (ContinuousMap.const (simplexParameter 0) a)).comp
      ⟨fun b ↦ (default, b), continuous_const.prodMk continuous_id⟩,
    commonEvalLabelFamily_mark X _ default⟩

theorem nativeConstantLabelAtPoint_read {n : ℕ} (a : SM X (n + 1))
    (x : (commonRealPointed X n).X) :
    (nativeConstantLabelAtPoint X a).f x =
      smallPowerTensorHomeo X n (sv a ((smallPowerTensorHomeo X n).symm x)) := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
