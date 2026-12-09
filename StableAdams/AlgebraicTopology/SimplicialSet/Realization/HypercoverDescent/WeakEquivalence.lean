module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CoskeletonTower
import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.RealizationConnectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hypercover descent, unconditionally

**`HyperDescent.isWeak_singAug_hypercover`**: for every augmented simplicial space `ε : Y ⟶ const T`
which is a hypercovering by local-section maps (`Cosk.IsHypercover ε`), the singular augmentation
`singAug ε : diag Sing Y ⟶ Sing T` is a weak equivalence. This is the conditional theorem
`isWeak_singAug_of_hypercover` (bounded descent along the coskeleton tower, the unit
factorization `η_aug`/`singAug_comp` and `bijective_diag_η`) with its connectivity hypothesis
discharged by `RealConn.realizationConnectivity`.
-/

universe u

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace HyperDescent

/-- **Hypercover descent.** -/
theorem isWeak_singAug_hypercover {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
    {ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T} (hY : Cosk.IsHypercover ε) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (SingDescent.singAug ε) :=
  isWeak_singAug_of_hypercover hY RealConn.realizationConnectivity

end HyperDescent

end StableAdams.EtaleHomotopyType
