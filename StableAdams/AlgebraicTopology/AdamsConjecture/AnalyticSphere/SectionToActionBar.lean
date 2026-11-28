module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusionTopRetraction
import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusionRetraction
public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereCoordinateProjection

@[expose] public section

/-!
# The raw analytic retraction compared with the sphere action bar

The regular comparison factor of the analytic rigid piece is weakly
contractible. Forgetting it keeps the sphere and all normalizer labels.
-/

open CategoryTheory Simplicial Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.GammaSpaceHomotopyTheory
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

open private analyticSphereRetrToEmptyTop_labels from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusionTopRetraction
open private analyticSphereRetrToEmptyTop_natural from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusionRetraction

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The actual analytic section, with the regular comparison factor forgotten. -/
def analyticSphereSectionToBar :
    E0an.obj (rigC PZ CT hRT J S) ⟶ diagSing (topDiag (anSphAct J S)) :=
  (anSecIso J S).hom ≫ diagSingMap (anForget J S)

private theorem analyticSphereProductIncl_forget :
    analyticSphereProductIncl J S ≫ anForget J S = fibIncl (anSphAct J S) := by
  have he : anForget J S = (anActSplitIso J S).hom ≫
      topFst (topDiag (anSphAct J S)) (topDiag (anRegAct J)) := rfl
  rw [analyticSphereProductIncl, he, Category.assoc, Iso.inv_hom_id_assoc]
  exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The inserted sphere becomes the literal action-bar fibre insertion. -/
theorem analyticSphereProductInclE0an_bar :
    analyticSphereProductInclE0an J S ≫ analyticSphereSectionToBar J S =
      diagSingMap (fibIncl (anSphAct J S)) := by
  unfold analyticSphereProductInclE0an analyticSphereSectionToBar
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← dsm_comp, analyticSphereProductIncl_forget]

end StableAdams.ArithmeticFractureSquare.PointNerve
