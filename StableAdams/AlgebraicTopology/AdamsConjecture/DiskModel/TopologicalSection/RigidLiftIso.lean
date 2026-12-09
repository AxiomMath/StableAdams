module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GradingTransport
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# The topological `GL(𝒟)` identification is natural for the actual rigid lifts

* **`liftP_eq`**: the actual lift `liftP d I U = Wtop.map fdRigC` of the topological `GL(𝒟)` sections is
  `Sing |fdφ|` followed by the grading cast `rigN_img`;
* **`topGLMayIso_inv_lift`**: `topGLMayIso⁻¹` carries it to `Sing Q N` of the realized pointed May functor
  `realFdS`, followed by the cast along `vecI_push`, `nz_imageRS`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-- **The actual rigid lift of the topological `GL(𝒟)` sections** is `Sing |fdφ|` followed by the grading cast
`rigN_img` (`liftP = Wtop.map fdRigC`). -/
theorem liftP_eq {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    liftP lftC Wtop (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) d I U =
      TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (fdφ (vecI I) (toPtMap d) (nz U.carrier)))) ≫
        TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map
          (Functor.whiskerRight (eqToHom (rigN_img fixedDGL d I U)) ptFunctor))) := by
  exact (congrArg (fun f => TopCat.toSSet.map (TopCat.ofHom f))
      ((congrArg StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight_comp _ _ ptFunctor)).trans
        (StableAdams.SimplicialSpaceRealization.map_comp _ _))).trans
    ((congrArg TopCat.toSSet.map (TopCat.ofHom_comp _ _)).trans (TopCat.toSSet.map_comp _ _))

/-- **The inverse of `topGLMayIso` is natural for the actual rigid lifts**: it carries the lift `liftP d I U` of
`WtopGL` to `Sing Q N` of the realized pointed May functor, followed by the grading cast. -/
theorem topGLMayIso_inv_lift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (topGLMayIso m I U).inv ≫ liftP lftC Wtop (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) d I U =
      TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (fdJ (vecI I) (toPtMap d) (nz U.carrier)).nerveMap)) ≫
        eqToHom (by rw [vecI_push d I, nz_imageRS d I U]) ≫
          (topGLMayIso n (MonoidGamma.push d I) (imageRS d I U)).inv := by
  rw [liftP_eq]
  exact sq_paste (isoK_inv_fd (vecI I) (toPtMap d) (nz U.carrier)) (isoK_cast (vecI_push d I) (nz_imageRS d I U))

end StableAdams.ArithmeticFractureSquare.ModP.Et
