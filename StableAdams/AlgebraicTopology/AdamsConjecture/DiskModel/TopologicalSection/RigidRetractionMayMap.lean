module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RaisingLoweringMap
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RaisingLoweringSquare
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# The realized May map into the topological `GL(𝒟)` section is natural for rigid retractions

* `mayLeg_natural`: the adjoint `diag Sing Z ⟶ Sing (Q Z)` of `qZ` is natural in `Z`;
* `topGLMayIso_inv_lower`: the inverse of the R16 identification `topGLMayIso` intertwines the actual retraction of
  `WtopGL` with `Sing Q` of realized lowering (from `topGLMayIso_lower_sq`);
* **`glMayToTop_lower`**, **`glMayToGU_lower`**: the weak equivalences `glMayToTop` and (at a positive grade)
  `glMayToGU` commute with the rigid retractions, the source map being the singular nerve of `realLower`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- **`mayLeg` is natural.** -/
theorem mayLeg_natural {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (φ : Z ⟶ Z') :
    diag.map (StableAdams.SimplicialSpaceRealization.singMap φ) ≫ mayLeg Z' =
      mayLeg Z ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map φ)) := by
  unfold mayLeg
  have hu := sSetTopAdj.unit.naturality (diag.map (StableAdams.SimplicialSpaceRealization.singMap φ))
  simp only [Functor.id_map, Functor.comp_map] at hu
  rw [← Category.assoc, hu, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  apply TopCat.hom_ext
  ext x
  exact StableAdams.SimplicialSpaceRealization.qZ_natural φ x

variable {n : ℕ} (I : Vec n)

/-- **The inverse of `topGLMayIso` is natural for rigid retractions.** -/
theorem topGLMayIso_inv_lower {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    (topGLMayIso n I S).inv ≫ (WtopGL n I).map (retr h) =
      TopCat.toSSet.map (TopCat.ofHom (lowerΦ I h)) ≫ (topGLMayIso n I T).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact topGLMayIso_lower_sq I h

/-- **The realized May map into the topological `GL(𝒟)` section is natural for rigid retractions**: the singular
nerve of realized lowering functor corresponds to the actual retraction map of `WtopGL`. -/
theorem glMayToTop_lower {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    glMayToTop n I S ≫ (WtopGL n I).map (retr h) =
      diag.map (StableAdams.SimplicialSpaceRealization.singMap (realLower dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _)
        realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _) (nz T.carrier)
        (nz S.carrier)).nerveMap) ≫ glMayToTop n I T := by
  unfold glMayToTop
  rw [Category.assoc, topGLMayIso_inv_lower, ← Category.assoc, ← Category.assoc, mayLeg_natural]
  rfl

/-- **`glMayToGU` is natural for rigid retractions**, at a positive grade: the universe-one singular nerve of
realized lowering functor corresponds to the actual retraction map of the topological `GL(𝒟)` section. -/
theorem glMayToGU_lower (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    glMayToGU S hc ≫ (GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).map (retr h) =
      SSet.uliftFunctor.{1, 0}.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap (realLower dglBlock dglGroupConds (vecI I)
        (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _)
        (nz T.carrier) (nz S.carrier)).nerveMap)) ≫ glMayToGU T hc := by
  have hn := (collapseNatIso hc).inv.naturality (SSet.uliftFunctor.{1, 0}.map ((WtopGL n I).map (retr h)))
  unfold glMayToGU
  change (_ ≫ (collapseNatIso hc).inv.app _) ≫ (collapseF _).map (SSet.uliftFunctor.{1, 0}.map
    ((WtopGL n I).map (retr h))) = _ ≫ _ ≫ (collapseNatIso hc).inv.app _
  rw [Category.assoc, ← hn, Functor.id_map, ← Category.assoc, ← Functor.map_comp, glMayToTop_lower,
    Functor.map_comp, Category.assoc]

end StableAdams.ArithmeticFractureSquare.ModP.Et
