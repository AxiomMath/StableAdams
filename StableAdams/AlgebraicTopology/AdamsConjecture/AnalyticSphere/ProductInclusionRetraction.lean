module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusionTopRetraction
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

/-!
# Raw lowering of the positive analytic sphere insertion

Apply diagonal singular to the comparison with the exact zero-support
retraction in analytic nerve coordinates.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

private theorem conjugation_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y X' Y' : C} {U V : D} (i : X ≅ X') (j : Y ≅ Y')
    (e : U ≅ F.obj X) (e' : V ≅ F.obj Y) (f : U ⟶ V) (g : X ⟶ Y)
    (h : f ≫ e'.hom = e.hom ≫ F.map g) :
    f ≫ (e'.hom ≫ F.map j.hom) =
      (e.hom ≫ F.map i.hom) ≫ F.map (i.inv ≫ g ≫ j.hom) := by
  rw [← Category.assoc f, h, Category.assoc, ← F.map_comp]
  rw [Category.assoc e.hom, ← F.map_comp, i.hom_inv_id_assoc]

private theorem analyticSphereRetrToEmptyTop_natural :
    E0an.map (retrCT J (Finset.empty_subset S)) ≫ (anSecIso J ∅).hom =
      (anSecIso J S).hom ≫ diagSingMap (analyticSphereRetrToEmptyTop J S) := by
  let F : (SimplexCategoryᵒᵖ ⥤ TopCat.{0}) ⥤ SSet.{0} :=
    (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ bisimplicialDiag
  exact conjugation_square F (anRigTopIso J S) (anRigTopIso J ∅)
    (E0anRigIso J S) (E0anRigIso J ∅) (E0an.map (retrCT J (Finset.empty_subset S)))
    (Functor.whiskerRight (retrSimpCoord fixedSN J (Finset.empty_subset S)).diagHom ptFunctor)
    (E0anRigIso_retr J (Finset.empty_subset S))

/-- The actual uncollapsed lowering of the sphere insertion is the
constant empty-support insertion. -/
theorem analyticSphereProductInclE0an_retr :
    analyticSphereProductInclE0an J S ≫ E0an.map (retrCT J (Finset.empty_subset S)) =
      diagSingMap (analyticSphereProductToEmpty J S) ≫ analyticSphereProductInclE0an J ∅ := by
  apply (cancel_mono (anSecIso J ∅).hom).mp
  simp only [analyticSphereProductInclE0an, Category.assoc,
    analyticSphereRetrToEmptyTop_natural, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← dsm_comp, ← dsm_comp, analyticSphereProductIncl_retr_top]

end StableAdams.ArithmeticFractureSquare.PointNerve
