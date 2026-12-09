module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion
import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-!
# The analytic sphere insertion lies over the identity labels

After the actual rigid retraction, the label projection reads the constant
identity-labelled vertex on this insertion.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

open private analyticSphereProductIncl_labels from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The sphere insertion followed by the actual nerve label projection is constant. -/
theorem analyticSphereProductIncl_label :
    analyticSphereProductIncl J S ≫ (forgetCoord (anAct J S)).topDiagHom =
      constBase (Pt (fixedSN.KI J).hom) (anSphXG fixedSN J S) := by
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro z
  exact Prod.ext rfl (analyticSphereProductIncl_labels J S s z)

end StableAdams.ArithmeticFractureSquare.PointNerve
