module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Basic
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.MatchingObject
import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.HypercoverLocalSections
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every analytic row of a pointed rigid hypercovering of a simplicial complex scheme

For a simplicial complex scheme `X : SimplicialObject (Over Spec ℂ)` and a pointed rigid hypercovering
`V : SimplicialRigidHypercover ℂ (X ⋙ Over.forget)` (literal `ℂ`, universe zero):

* `hypRow X V n = (V.hc n).W ⋙ Over.map (X_n ⟶ Spec ℂ)`, the `n`-th row over `Spec ℂ`; `hypRow_forget`: its
  underlying simplicial scheme is the `n`-th row of the bisimplicial scheme `V.bisimplicial`;
  `hypRowAug_left`: the underlying maps of its augmentation are the structure maps (`overAugmentation`);
* **`isHypercover_hypRow`**: `AnRow.IsHypercover (rowEps (X_n).hom (V.hc n).W)` for every `n`, i.e. the actual
  analytic row `hypRow X V n ⋙ ptFunctor` with its actual augmentation to `ptFunctor.obj (X.obj n)` has local
  continuous sections of `ε₀` and of every matching map. No hypothesis beyond the data of `V`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace AnRow

variable (X : SimplicialObject (Over SpecC)) (V : StableAdams.EtaleHomotopyType.SimplicialRigidHypercover ℂ (X ⋙ Over.forget SpecC))

/-- **The `n`-th row over `Spec ℂ`.** -/
noncomputable abbrev hypRow (n : SimplexCategoryᵒᵖ) : SimplicialObject (Over SpecC) :=
  rowSO (X.obj n).hom (V.hc n.unop).W

/-- The row's underlying simplicial scheme is the row of the bisimplicial scheme. -/
theorem hypRow_forget (n : SimplexCategoryᵒᵖ) :
    hypRow X V n ⋙ Over.forget SpecC = (StableAdams.EtaleHomotopyType.SimplicialRigidHypercover.bisimplicial V).obj n :=
  rfl

/-- The augmentation of the row has the structure maps of the hypercovering as underlying maps. -/
theorem hypRowAug_left (n k : SimplexCategoryᵒᵖ) :
    ((rowAug (X.obj n).hom (V.hc n.unop).W).app k).left = ((V.hc n.unop).W.obj k).hom :=
  rfl

/-- The analytic row and its augmentation target. -/
theorem rowEps_target (n : SimplexCategoryᵒᵖ) :
    ptFunctor.obj (Over.mk (X.obj n).hom) = ptFunctor.obj (X.obj n) :=
  rfl

/-- **Every analytic row of a pointed rigid hypercovering is a hypercovering by local continuous sections.** -/
theorem isHypercover_hypRow (n : SimplexCategoryᵒᵖ) : IsHypercover (rowEps (X.obj n).hom (V.hc n.unop).W) :=
  isHypercover_row (X.obj n).hom (V.hc n.unop)

end AnRow

end StableAdams.AlgebraicPermutativeCategories
