module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.StabilizationToLevel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy equivalence `B_sing(𝒯_{≤k}) ≃ B_sing 𝒰`

* **`stageLow k : 𝒰 → 𝒯_{≤k}`**, stage `k` into `𝒯_{≤k}`; **`stageLow_transportF`**: `stageLow k ⋙ transportF k = 𝟭`;
* **`stabLow k : 𝟭 ⇒ transportF k ⋙ stageLow k`**: the stabilization transformation, corestricted to
  `𝒯_{≤k}` (its targets `(m + (k − n), k)` lie at level `k`); **`stabLowHomotopy k`**: the resulting
  homotopy `𝟭 ≃ transportF k ⋙ stageLow k` on `B_sing(𝒯_{≤k})`.

So `transportF k` is a homotopy equivalence on `B_sing`, with homotopy inverse `stageLow k`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

variable (k : ℕ)

/-- **Stage `k` into `𝒯_{≤k}`.** -/
abbrev stageLow : ContArrowFunctor uContPermCat.toContArrowCat (lowCat k) := (stageL k).comp (levelInLow k)

theorem stageLow_transportF : (stageLow k).comp (transportF k) = ContArrowFunctor.id _ := stageL_transportF k

theorem stabLv_mem (a : (lowCat k).Ob) : stabLv k (lowObOf k a) ∈ subMor telCat (lowSet k) := by
  have hs : telCat.src (stabLv k (lowObOf k a)) = lowObOf k a := (stabToLevel k).src_app a
  have ht : telCat.tgt (stabLv k (lowObOf k a)) = ((transportF k).comp (stageT k)).obMap a :=
    (stabToLevel k).tgt_app a
  refine ⟨?_, ?_⟩
  · rw [hs]
    exact (show lowSet k from a).2
  · rw [ht]
    exact le_of_eq (Nat.zero_add k)

/-- **The stabilization transformation inside `𝒯_{≤k}`.** -/
def stabLow : ContArrowFunctor.ContNatTrans (ContArrowFunctor.id (lowCat k)) ((transportF k).comp (stageLow k)) where
  app a := (⟨stabLv k (lowObOf k a), stabLv_mem k a⟩ : subMor telCat (lowSet k))
  continuous_app := by
    have := (lowCat k).cgOb
    exact continuous_toKSpace_of ((stabToLevel k).continuous_app.subtype_mk _)
  src_app a := Subtype.ext ((stabToLevel k).src_app a)
  tgt_app a := Subtype.ext ((stabToLevel k).tgt_app a)
  naturality F := Subtype.ext ((stabToLevel k).naturality F)

/-- **The homotopy `𝟭 ≃ transportF k ⋙ stageLow k` on `B_sing(𝒯_{≤k})`.** -/
noncomputable def stabLowHomotopy :
    SSet.Homotopy (ContArrowFunctor.id (lowCat k)).singNerveMap ((transportF k).comp (stageLow k)).singNerveMap :=
  (stabLow k).singHomotopy

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
