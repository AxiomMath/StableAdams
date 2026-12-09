module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.StageHomology
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeConeComponents
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The line actions on the homology of `B_sing 𝒰` and `B_sing S⁻¹𝒰`

Integral homology `H_n(−) = H_n(−; ℤ)` (Mathlib simplicial homology in `ModuleCat ℤ`).

* **`uLineH`, `sLineH`, `sUnitH`**: the line actions `H(trU 1)` on `H_n(B_sing 𝒰)` and `H(trF (1,0))` on
  `H_n(B_sing S⁻¹𝒰)`, and the unit `H(unitA)`, which is the strict Γ-unit at level one;
* **`sUnitH_comm`**: `sUnitH ∘ uLineH = sLineH ∘ sUnitH`, from the strict square `unitA_trU`;
  **`sLineH_bijective`**: the target line action is bijective.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Polynomial Module StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-! ### The converse of the sequential localization criterion -/

/-! ### The homology unit and line actions of the localization -/

/-- Integral homology of `B_sing 𝒰`. -/
abbrev HU (n : ℕ) : ModuleCat ℤ := uNerve.homology (ModuleCat.of ℤ ℤ) n

/-- Integral homology of `B_sing S⁻¹𝒰`. -/
abbrev HS (n : ℕ) : ModuleCat ℤ := sNerve.homology (ModuleCat.of ℤ ℤ) n

/-- The line action on `H_n(B_sing 𝒰)`. -/
def uLineH (n : ℕ) : HU n →ₗ[ℤ] HU n := (SSet.homologyMap (trU 1).singNerveMap (ModuleCat.of ℤ ℤ) n).hom

/-- The line action on `H_n(B_sing S⁻¹𝒰)`. -/
def sLineH (n : ℕ) : HS n →ₗ[ℤ] HS n := (SSet.homologyMap (trF (1, 0)).singNerveMap (ModuleCat.of ℤ ℤ) n).hom

/-- The homology unit `H_n(B_sing 𝒰) → H_n(B_sing S⁻¹𝒰)` (the level-one strict Γ-unit). -/
def sUnitH (n : ℕ) : HU n →ₗ[ℤ] HS n := (SSet.homologyMap unitA.singNerveMap (ModuleCat.of ℤ ℤ) n).hom

/-- **The unit intertwines the two line actions.** -/
theorem sUnitH_comm (n : ℕ) : sUnitH n ∘ₗ uLineH n = sLineH n ∘ₗ sUnitH n := by
  have e := congrArg (fun Φ => SSet.homologyMap (ContArrowFunctor.singNerveMap Φ) (ModuleCat.of ℤ ℤ) n) unitA_trU
  simp only [ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp] at e
  exact congrArg ModuleCat.Hom.hom e

/-- **The line acts bijectively on `H_n(B_sing S⁻¹𝒰)`.** -/
theorem sLineH_bijective (n : ℕ) : Function.Bijective (sLineH n) := by
  have := (isIso_homologyMap_trLine (ModuleCat.of ℤ ℤ) n).1
  exact ConcreteCategory.bijective_of_isIso (SSet.homologyMap (trF (1, 0)).singNerveMap (ModuleCat.of ℤ ℤ) n)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
