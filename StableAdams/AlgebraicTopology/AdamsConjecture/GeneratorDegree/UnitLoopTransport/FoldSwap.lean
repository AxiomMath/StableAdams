module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

/-- Exchange the folded factors using the actual localized symmetry of the cofibrant factors. -/
def foldSwap (p : ℕ) (X Y : CofSp) : obP p Y ⊗ obP p X ≅ obP p X ⊗ obP p Y :=
  Functor.Monoidal.μIso (obPF p) Y X ≪≫ (obPF p).mapIso (β_ Y X) ≪≫
    (Functor.Monoidal.μIso (obPF p) X Y).symm

theorem foldSwap_natural (p : ℕ) (X Y : CofSp) (g : Y ⟶ Y) :
    (foldSwap p X Y).hom ≫ (obP p X ◁ (obPF p).map g) =
      ((obPF p).map g ▷ obP p X) ≫ (foldSwap p X Y).hom := by
  let F := obPF p
  simp only [foldSwap, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc F g X]
  rw [← F.map_comp_assoc, BraidedCategory.braiding_naturality_left g X, F.map_comp]
  simp only [Functor.Monoidal.map_whiskerLeft, Category.assoc]
  change _ = _ ≫ _ ≫ _ ≫ _ ≫ Functor.LaxMonoidal.μ F X Y ≫ Functor.OplaxMonoidal.δ F X Y
  rw [Functor.Monoidal.μ_δ F X Y, Category.comp_id]

private abbrev foldedVertex (p : ℕ) (X Y : CofSp) :=
  vtx p ((pushA fold2).obj (pairFam X Y))

private abbrev invertibleCore (p : ℕ) := K (Pp p) (hmP p)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
