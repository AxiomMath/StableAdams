module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Components
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Object vertices of the localization and their rank

* `sObjVertex o`: the vertex of `sGamma(𝟏)` given by an object `o = (m, n)` of `S⁻¹𝒰` (through
  `oneSingIso`);
* **`sPi0Rank_sObjVertex`**: its rank is `m − n` (`sRho o`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
 StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- The vertex of `sGamma(𝟏)` given by an object of the localization. -/
def sObjVertex (o : ℕ × ℕ) : (sGamma.level 1) _⦋0⦌ :=
  (oneSingIso sContPermCat).inv.app _ (sContPermCat.toContArrowCat.singBase (o : sContPermCat.toContArrowCat.Ob) (op ⦋0⦌))

/-- **The rank of an object vertex is `m − n`.** -/
theorem sPi0Rank_sObjVertex (o : ℕ × ℕ) : sPi0Rank (SSet.π₀.mk (sObjVertex o)) = sRho o := by
  rw [sPi0Rank_mk]
  have : sEps.singNerveMap.app (op ⦋0⦌) (sObjVertex o) =
      sContPermCat.toContArrowCat.singBase (o : sContPermCat.toContArrowCat.Ob) (op ⦋0⦌) := by
    change ((oneSingIso sContPermCat).inv ≫ (oneSingIso sContPermCat).hom).app _ _ = _
    rw [Iso.inv_hom_id]; rfl
  rw [this]
  rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
