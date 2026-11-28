module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Diagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Postcomposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Input naturality of the rigid diagrams and of the evaluation transformation

For a morphism `f : A ⟶ B` of sectioned `X`-fibrations:

* **`rigidPostNat f I`**: postcomposition of the coefficients as a natural transformation of rigid diagrams
  `rigidDiagram A ⟶ rigidDiagram B` (`rigPost_rigBarMap`);
* **`rigidEvalNat_post`**: the evaluation transformations commute with it,
  `rigidPostNat f ≫ Π^B = Π^A ≫ Sing(f)` (whiskered actual target map `targetSections f`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.PrincipalizationPushforward
open StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable {X : SmashPow.PtSSet.{u}} {A B : Sectioned X} (f : A ⟶ B)

/-- **Postcomposition with an input morphism as a transformation of rigid diagrams.** -/
def rigidPostNat {m : ℕ} (I : Vec m) : rigidDiagram A.underlying X I ⟶ rigidDiagram B.underlying X I where
  app S := (rigPost f I S).functor.singNerveMap
  naturality S T g := by
    change (rigBarMap A.underlying X I g).functor.singNerveMap ≫ (rigPost f I T).functor.singNerveMap =
      (rigPost f I S).functor.singNerveMap ≫ (rigBarMap B.underlying X I g).functor.singNerveMap
    rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, rigPost_rigBarMap]

/-- **The evaluation transformation is natural in the input sectioned fibration.** -/
theorem rigidEvalNat_post {m : ℕ} (I : Vec m) :
    rigidPostNat f I ≫ rigidEvalNat B.underlying X I =
      rigidEvalNat A.underlying X I ≫ Functor.whiskerRight (targetSections f.val m I) TopCat.toSSet := by
  ext S : 2
  change (rigPost f I S).functor.singNerveMap ≫ rigidEvalAug B.underlying X I S =
    rigidEvalAug A.underlying X I S ≫ TopCat.toSSet.map ((targetSections f.val m I).app S)
  rw [rigidEvalAug_post, discMap_singIso]
  simp only [rigidEvalAug, evalAug, Category.assoc]
  rfl

end StableAdams.SectionedFibrationClassification.CBar
