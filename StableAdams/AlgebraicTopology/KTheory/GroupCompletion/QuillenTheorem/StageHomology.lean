module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeCone
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.TranslationWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope stages on homology

Coefficients: any `R : C`, with `C` preadditive with coproducts and homology (Mathlib's simplicial homology
`SSet.homology`).

* **`homologyMap_stage_succ`**: `H(stage k) = H(trU 1) ≫ H(stage (k+1))`, by the stage homotopy and Mathlib's
  homotopy invariance `SSet.Homotopy.congr_homologyMap`;
* **`isIso_homologyMap_trLine`**: the translations of `B_sing S⁻¹𝒰` by the line `(1, 0)` and by its
  formal inverse `(0, 1)` are homology isomorphisms, in every degree;
* **`stageF_succ_eq`**: `stage (k+1) = stage k ⋙ trF (0, 1)` strictly; **`stage_line_eq`**:
  `trU 1 ⋙ stage (k+1) = stage (k+1) ⋙ trF (1, 0)` strictly.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- The singular nerve of the unitary category. -/
abbrev uNerve : SSet := uContPermCat.toContArrowCat.singNerve

/-! ### Strict relations between stages and translations -/

/-- **Stage `k+1` is stage `k` followed by the formal inverse line.** -/
theorem stageF_succ_eq (k : ℕ) : stageF (k + 1) = (stageF k).comp (trF (0, 1)) := by
  change unitA.comp (trF (0, k + 1)) = unitA.comp ((trF (0, k)).comp (trF (0, 1)))
  rw [trF_comp]
  rfl

/-- **The line on `𝒰` and on `S⁻¹𝒰` are intertwined by every positive stage.** -/
theorem stage_line_eq (k : ℕ) : (trU 1).comp (stageF (k + 1)) = (stageF (k + 1)).comp (trF (1, 0)) := by
  have e1 : (trU 1).comp (stageF (k + 1)) = unitA.comp ((trF (1, 0)).comp (trF (0, k + 1))) := by
    change ((trU 1).comp unitA).comp (trF (0, k + 1)) = _
    rw [unitA_trU]; rfl
  have e2 : (stageF (k + 1)).comp (trF (1, 0)) = unitA.comp ((trF (0, k + 1)).comp (trF (1, 0))) := rfl
  rw [e1, e2, trF_comp, trF_comp]
  congr 2
  exact Prod.ext (by change 1 + 0 = 0 + 1; rfl) (by change 0 + (k + 1) = k + 1 + 0; omega)

section Homology

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C] (R : C)

/-- **Consecutive stages agree on homology.** -/
theorem homologyMap_stage_succ (k n : ℕ) :
    SSet.homologyMap (stageF k).singNerveMap R n =
      SSet.homologyMap (trU 1).singNerveMap R n ≫ SSet.homologyMap (stageF (k + 1)).singNerveMap R n := by
  rw [← SSet.homologyMap_comp]
  exact SSet.Homotopy.congr_homologyMap (stageHomotopy k) R n

theorem homologyMap_stage_succ' (k n : ℕ) :
    SSet.homologyMap (stageF (k + 1)).singNerveMap R n =
      SSet.homologyMap (stageF k).singNerveMap R n ≫ SSet.homologyMap (trF (0, 1)).singNerveMap R n := by
  rw [← SSet.homologyMap_comp, ← ContArrowFunctor.singNerveMap_comp, ← stageF_succ_eq]

/-- **The line and its formal inverse are homology isomorphisms.** -/
theorem isIso_homologyMap_trLine (n : ℕ) :
    IsIso (SSet.homologyMap (trF (1, 0)).singNerveMap R n) ∧
      IsIso (SSet.homologyMap (trF (0, 1)).singNerveMap R n) := by
  have e1 := SSet.Homotopy.congr_homologyMap lineHomotopy_left R n
  have e2 := SSet.Homotopy.congr_homologyMap lineHomotopy_right R n
  rw [SSet.homologyMap_id, SSet.homologyMap_comp] at e1 e2
  exact ⟨⟨_, e1.symm, e2.symm⟩, ⟨_, e2.symm, e1.symm⟩⟩

end Homology

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
