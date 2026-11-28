module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ D : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj D)]

def nativeZeroTupleOfGrade {n : ℕ} (R : Vec n) : SObj CofSp n :=
  ⟨n, Fin.succ, fun i ↦ powerSlotSpectrum X 0 (R.1 i.succ)⟩

theorem mayOperatorBarTuple_zeroOfGrade (s : (mayOperatorBar X) _⦋0⦌) :
    mayOperatorBarTuple X s = nativeZeroTupleOfGrade X (mayOperatorBarGrade X s) := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
