module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace StableAdams.EvenPicardSpectrum

def unaryNatGrade : ℕ ≃ ULift.{1} (Vec 1) where
  toFun k := ⟨⟨fun j => if j = 0 then 0 else k, by simp⟩⟩
  invFun i := i.down.val 1
  left_inv k := rfl
  right_inv := by
    rintro ⟨⟨v, hv⟩⟩
    apply ULift.ext
    apply Subtype.ext
    funext j
    fin_cases j
    · exact hv.symm
    · rfl

end StableAdams.EvenPicardSpectrum
