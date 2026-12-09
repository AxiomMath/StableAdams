module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.UnitaryBarCoproduct
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level `k` of the telescope subcategory

* **`levelSet k`**, **`levelCat k := fullSub telCat (levelSet k)`**: the full internal subcategory of `𝒯` on the
  objects `(n, k)` (k-ified subspace topologies, `fullSub`);
* **`stageL k : 𝒰 → levelCat k`**, the corestriction of stage `k`.
-/

noncomputable section

open CategoryTheory Matrix Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (k : ℕ)

/-- Objects of `𝒯` at level `k`. -/
def levelSet : Set telCat.Ob := {a | (show ℕ × ℕ from a).2 = k}

/-- **Level `k` of `𝒯`** as a full internal subcategory. -/
abbrev levelCat : ContArrowCat.{0} := fullSub telCat (levelSet k)

theorem stageT_obMap_mem (n : uContPermCat.toContArrowCat.Ob) : (stageT k).obMap n ∈ levelSet k :=
  Nat.zero_add k

/-- **Stage `k`, corestricted to level `k`.** -/
def stageL : ContArrowFunctor uContPermCat.toContArrowCat (levelCat k) where
  obMap n := (⟨(stageT k).obMap n, stageT_obMap_mem k n⟩ : levelSet k)
  morMap u := (⟨(stageT k).morMap u, by rw [(stageT k).src_morMap]; exact stageT_obMap_mem k _,
    by rw [(stageT k).tgt_morMap]; exact stageT_obMap_mem k _⟩ : subMor telCat (levelSet k))
  continuous_obMap := continuous_of_discreteTopology
  continuous_morMap := by
    have := uContPermCat.toContArrowCat.cgMor
    exact continuous_toKSpace_of ((stageT k).continuous_morMap.subtype_mk _)
  src_morMap u := Subtype.ext ((stageT k).src_morMap u)
  tgt_morMap u := Subtype.ext ((stageT k).tgt_morMap u)
  morMap_ident a := Subtype.ext ((stageT k).morMap_ident a)
  morMap_comp f g h := Subtype.ext ((stageT k).morMap_comp f g h)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
