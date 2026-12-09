module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.NecklaceSpine
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.Filtration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `ReplGadget` and L3b

* `SH_wcontr`: every iterated replacement `Lᵏ Yᵢ` of a necklace or right cone is a gadget
  (`𝔖(Lᵏ Yᵢ)(a, b)` weakly contractible): for `k = 0` this is `GadgetBarConstruction.gadget_contr`, and the unit
  `Lᵏ Yᵢ ⟶ Lᵏ⁺¹ Yᵢ` is inner anodyne, so its rigidification is a weak equivalence on homs
  (`rig_hom_weak_of_innerAnodyne`);
* **`repl_gadget : InnerAnodyneReplacement.ReplGadget`**;
* **`uE_t2`**: for every quasicategory `E`, the derived rigidification unit
  `InnerHornRigidification.uE E : E ⟶ N_hc(Q 𝔖 E)` is a categorical equivalence (`CET.T2`).
-/

open CategoryTheory Simplicial

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

/-- **Every iterated replacement of a necklace or a right cone is a gadget.** -/
theorem SH_wcontr (i : GIdx) (k : ℕ) : WContr (SH Lq.{u} ℓq (i, k)) := by
  induction k with
  | zero => exact gadget_contr i
  | succ k ih =>
    exact wcontr_of_weak' _ (rig_hom_weak_of_innerAnodyne (ℓq.app (LP Lq k (GY i)))
      (ℓq_innerAnodyne _) _ _) ih

/-- **Membership I**: `InnerAnodyneReplacement.ReplGadget`. -/
theorem repl_gadget : ReplGadget.{u} := fun i k => SH_wcontr i (k + 1)

/-- **L3b**: the derived rigidification unit of a quasicategory is a categorical equivalence. -/
theorem uE_t2 : ∀ (E : SSet.{u}) [E.Quasicategory], StableAdams.SectionedFibrationClassification.CET.T2 (InnerHornRigidification.uE E) :=
  fun E _ => uE_t2_of_gadget repl_gadget E

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
