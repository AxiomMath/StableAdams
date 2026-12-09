module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidLiftIso
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidRetractionMayMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# The realized May map into the topological `GL(𝒟)` section is natural for the actual rigid lifts

* `mayLeg_cast` (generic), `paste3` (generic);
* **`glMayToTop_lift`**: `glMayToTop ≫ liftP d I U = diag Sing N(realFdS) ≫ cast ≫ glMayToTop`, for every pointed
  `d`, grading `I` and support `U` (`topGLMayIso_inv_lift`, `mayLeg_natural`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- `mayLeg` commutes with casts along equalities of simplicial spaces. -/
theorem mayLeg_cast {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (h : Z = Z')
    (h₁ : TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z)) = TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z')))
    (h₂ : diag.obj (StableAdams.SimplicialSpaceRealization.singBis Z) = diag.obj (StableAdams.SimplicialSpaceRealization.singBis Z')) :
    mayLeg Z ≫ eqToHom h₁ = eqToHom h₂ ≫ mayLeg Z' := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Pasting three squares (generic). -/
theorem paste3 {𝒞 : Type*} [Category 𝒞] {A B C D E F G H : 𝒞} {Dm : A ⟶ B} {L : A ⟶ C} {L' : B ⟶ D} {S : C ⟶ D}
    {c : D ⟶ E} {c' : B ⟶ F} {L'' : F ⟶ E} {V : C ⟶ G} {x : G ⟶ H} {W : E ⟶ H}
    (h₁ : Dm ≫ L' = L ≫ S) (h₂ : L' ≫ c = c' ≫ L'') (h₃ : V ≫ x = S ≫ c ≫ W) :
    L ≫ V ≫ x = Dm ≫ c' ≫ L'' ≫ W := by
  rw [h₃, ← Category.assoc, ← h₁, Category.assoc, ← Category.assoc L', h₂, Category.assoc]

set_option maxHeartbeats 0 in
/-- **The realized May map into the topological `GL(𝒟)` section is natural for the actual rigid lifts**: the
singular nerve of realized pointed May functor, followed by the grading cast, corresponds to `liftP`. -/
theorem glMayToTop_lift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    glMayToTop m I U ≫ liftP lftC Wtop (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) d I U =
      diag.map (StableAdams.SimplicialSpaceRealization.singMap (fdJ (vecI I) (toPtMap d) (nz U.carrier)).nerveMap) ≫
        eqToHom (by rw [vecI_push d I, nz_imageRS d I U]) ≫ glMayToTop n (MonoidGamma.push d I) (imageRS d I U) := by
  have hZ : (actJ (imgGrading (vecI I) (toPtMap d)) (dI (vecI I) (toPtMap d) (nz U.carrier))).actionCat.internalNerve =
      glNerve n (MonoidGamma.push d I) (imageRS d I U) := by
    rw [vecI_push d I, nz_imageRS d I U]
  exact (Category.assoc _ _ _).trans (paste3 (mayLeg_natural (fdJ (vecI I) (toPtMap d) (nz U.carrier)).nerveMap)
    (mayLeg_cast hZ (by rw [hZ]) (by rw [hZ])) (topGLMayIso_inv_lift d I U))

end StableAdams.ArithmeticFractureSquare.ModP.Et
