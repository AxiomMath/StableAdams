module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.LevelwiseSingular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal singular augmentation

For a simplicial space `Z` with an augmentation `aug : Z ⟶ const T`,
`diagAug aug : diag(R_b Z) ⟶ R_b T` is the diagonal singular augmentation `σ ↦ aug ∘ σ`.
-/

noncomputable section

open CategoryTheory Opposite Topology Simplicial StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
  (aug : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

theorem aug_naturality_apply {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (z : Z.obj m) :
    aug.app n (Z.map θ z) = aug.app m z :=
  ConcreteCategory.congr_hom (aug.naturality θ) z

/-- The diagonal singular augmentation `diag(R_b Z) ⟶ R_b T`, `σ ↦ aug ∘ σ`. -/
def diagAug : diag.obj (singBis Z) ⟶ TopCat.toSSet.obj T where
  app n := (TopCat.toSSet.map (aug.app n)).app n
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun (σ : (TopCat.toSSet.obj (Z.obj n)).obj n) => ?_
    change (TopCat.toSSet.map (aug.app m)).app m ((TopCat.toSSet.obj (Z.obj m)).map θ
        ((TopCat.toSSet.map (Z.map θ)).app n σ)) =
      (TopCat.toSSet.obj T).map θ ((TopCat.toSSet.map (aug.app n)).app n σ)
    apply (T.toSSetObjEquiv m).injective
    ext w
    exact aug_naturality_apply aug θ _

end StableAdams.SimplicialSpaceRealization
