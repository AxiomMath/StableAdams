module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Components
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftBaseArrow
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.SimplicialEnrichment
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Postcomposition on loop mapping spaces preserves the identity loop

`lmapMap_idLoop`: for a map `f : X ⟶ Y` of simplicial sets and a vertex `y` of `X`, the induced map
`LMap(y, y) ⟶ LMap(f y, f y)` sends the identity loop at `y` to the identity loop at `f y`.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory HomotopicalAlgebra

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.PicardSHom

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.PicardFundamentalGroup

universe u

/-- Postcomposition sends the identity loop to the identity loop. -/
theorem lmapMap_idLoop {X Y : SSet.{u}} (f : X ⟶ Y) (y : X _⦋0⦌) :
    (NLMap.lmapMap f y y).app _ (ofPt y RelativeMorphism.const) =
      ofPt (f.app _ y) RelativeMorphism.const := by
  apply Subtype.ext
  change f.app _ (SSet.yonedaEquiv (SSet.const y)) = SSet.yonedaEquiv (SSet.const (f.app _ y))
  rw [Core.yoneda_const, Core.yoneda_const, NatTrans.naturality_apply]

variable (p : ℕ)

attribute [local instance] Core.LMap_kanComplex

attribute [local instance] StableAdams.SmashingLocalization.symSimplicial

end StableAdams.PLocalStableAdamsConjecture.PicardSHom
