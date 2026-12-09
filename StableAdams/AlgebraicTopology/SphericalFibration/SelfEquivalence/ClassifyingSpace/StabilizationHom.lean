module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.TensorByObject
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})

/-- The stabilization map on the actual monoid of based self-equivalences. -/
def selfEqTensorOneHom (k : ℕ) : ContinuousMonoidHom (SM X k) (SM X (k+1)) where
  toFun f := tMs X k 1 f 1
  map_one' := tMs_one k 1
  map_mul' f g := by simpa only [one_mul] using tMs_mul k 1 f g 1 1
  continuous_toFun := ((continuous_tMs (X := X) k 1)).comp (continuous_toKSpace_of_cg (continuous_id.prodMk continuous_const))

/-- This is the label of the actual right-tensored arrow at every rank. -/
theorem selfEqTensorOneHom_arrow (k : ℕ) (f : SM X k) :
    (tensorRightK (selfEqDiscreteFixedSmash X).toKPermCat
      ((selfEqDiscreteFixedSmash X).obEquiv.symm ⟨1, PUnit.unit⟩)).morMap
      ((selfEqDiscrete X).mkA k PUnit.unit f) =
    (selfEqDiscrete X).mkA (k+1) PUnit.unit (selfEqTensorOneHom X k f) := rfl

/-- At positive rank the monoid map smashes the representative with the identity. -/
theorem selfEqTensorOneHom_succ (j : ℕ) (f : SM X (j+1)) :
    selfEqTensorOneHom X (j+1) f =
      smashT (eP X j 0) (eP_rpt j 0) f 1 := rfl

end StableAdams.EvenPicardSpectrum
