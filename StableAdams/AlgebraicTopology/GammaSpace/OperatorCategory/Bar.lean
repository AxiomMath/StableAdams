module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.TwoSidedBar
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.EnrichedCategory
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The operator category `ℱ` as a simplicially enriched category

`Fcat` is the category `ℱ` of finite pointed sets and based maps, as a simplicially enriched
category on `FinPt` with the discrete hom simplicial sets `discHom`.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma
open StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.SBar FinPt PtSSet

/-! ### The enriched category `ℱ` -/

/-- **`ℱ`**, based maps with discrete hom simplicial sets. -/
abbrev Fcat : SCat FinPt where
  hom := discHom
  id a _ := 𝟙 a
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  map_id _ := rfl
  map_comp _ _ _ := rfl

end StableAdams.GammaSpaceHomotopyTheory.UniversePolymorphicOperatorBar.OpBar
