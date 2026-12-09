module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The assembled graded May diagram and the grade diagram

* `fbA G : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet`, for a graded Γ-space `G`, is the
  assembled diagram `E(𝐧) = ⊔_I E_I(𝐧)` (the underlying simplicial sets of the Γ-space, all Γ
  arrows); `fbA_GL` is the one of the k-native graded May Γ-space `mayGradedK PGL` of the complex
  general-linear data.
* `fbG : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ Type` is the grade diagram `𝐧 ↦ ℕⁿ`
  (`MonoidGamma.pointedFunctor ℕ` forgetting the basepoint); `fbG.obj 𝟎` is a subsingleton.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

/-! ### The zero object and the grade diagram -/

/-- **The grade diagram** `𝐧 ↦ ℕⁿ`. -/
abbrev fbG : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ Type := MonoidGamma.pointedFunctor ℕ ⋙ PtSSet.forgetPt

instance vec0_subsingleton : Subsingleton (MonoidGamma.Vec ℕ (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)) :=
  ⟨fun a b => Subtype.ext (funext fun s => by rw [Subsingleton.elim s 0, a.2, b.2])⟩

instance fbG_zero_subsingleton : Subsingleton (fbG.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)) :=
  inferInstanceAs (Subsingleton (MonoidGamma.Vec ℕ (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)))

/-! ### The assembled diagram and its grade map -/

variable (G : GradedGamma.{0})

/-- **The assembled diagram** `E(𝐧) = ⊔_I E_I(𝐧)` with all Γ arrows. -/
abbrev fbA : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{0} := G.E.obj ⋙ PtSSet.toSSet

variable {G} (X : RigS G)

variable {G' : GradedGamma.{0}}

/-! ### The concrete general-linear value -/

/-- The assembled general-linear diagram. -/
abbrev fbA_GL : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{0} := fbA (mayGradedK PGL)

end StableAdams.ConnectiveComplexKTheory.GammaBar
