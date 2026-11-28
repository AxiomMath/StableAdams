module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.EvaluationNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the rigid auxiliary bars and of their evaluation in the input sectioned fibration

For a morphism `f : A ⟶ B` of sectioned `X`-fibrations and a rigid subset `U`:

* **`rigPost f I U`**: postcomposition of the unchanged coefficient `p` with the actual target map,
  `B(V_I(U) × H, M^I × H, P_I(A)) → B(V_I(U) × H, M^I × H, P_I(B))` (identity on coordinates and labels);
* **`rigPost_ins`**, **`rigPost_proj`**: it commutes with the rigid insertion and projection (into the full bar,
  `coefPost`); **`rigPost_rigBarMap`**: with every rigid structure map;
* **`rigidEval_post`**, **`rigidEvalAug_post`**: the evaluation on rigid values is natural in the input,
  `ev^B ∘ B(f) = f_S ∘ ev^A`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.PrincipalizationPushforward
open StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable {X : SmashPow.PtSSet.{u}} {A B : Sectioned X} (f : A ⟶ B)

/-- **Postcomposition with an input morphism on the rigid auxiliary bars.** -/
def rigPost {m : ℕ} (I : Vec m) (U : RS m) :
    KCorrK (rigidAction (PB X) (mayGrade I) U) (coefAct X I A.underlying)
      (rigidAction (PB X) (mayGrade I) U) (coefAct X I B.underlying) where
  φ c := c
  ψ _ l := l
  Q _ p := postPE f m I p
  continuous_φ := continuous_id
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := (postPE f m I).continuous.comp (continuous_snd.comp continuous_kspace_val)
  endpoint _ _ := rfl
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ l p := postPE_actP f I (labGK X I l) p

theorem rigPost_ins {m : ℕ} (I : Vec m) (U : RS m) :
    KCorrK.comp (insBar B.underlying X I U) (rigPost f I U) =
      KCorrK.comp (coefPost f I) (insBar A.underlying X I U) :=
  kcorrK_ext rfl rfl rfl

theorem rigPost_proj {m : ℕ} (I : Vec m) (U : RS m) :
    KCorrK.comp (projBar B.underlying X I U) (coefPost f I) =
      KCorrK.comp (rigPost f I U) (projBar A.underlying X I U) :=
  kcorrK_ext rfl rfl rfl

theorem rigPost_rigBarMap {m : ℕ} (I : Vec m) {S T : RS m} (g : S ⟶ T) :
    KCorrK.comp (rigBarMap B.underlying X I g) (rigPost f I S) =
      KCorrK.comp (rigPost f I T) (rigBarMap A.underlying X I g) :=
  kcorrK_ext rfl rfl rfl

/-- **The evaluation on rigid values is natural in the input sectioned fibration.** -/
theorem rigidEval_post {m : ℕ} (I : Vec m) (S : RS m) :
    (rigPost f I S).functor.comp ((insBar B.underlying X I S).functor.comp (evalFunctor B.underlying X I S)) =
      ((insBar A.underlying X I S).functor.comp (evalFunctor A.underlying X I S)).comp
        (discMap ((targetSections f.val m I).app S).hom) :=
  KCorrK.functor_ext rfl rfl

theorem rigidEvalAug_post {m : ℕ} (I : Vec m) (S : RS m) :
    (rigPost f I S).functor.singNerveMap ≫ rigidEvalAug B.underlying X I S =
      (insBar A.underlying X I S).functor.singNerveMap ≫ (evalFunctor A.underlying X I S).singNerveMap ≫
        (discMap ((targetSections f.val m I).app S).hom).singNerveMap ≫ (discCat.singIso inferInstance).hom := by
  have h := congrArg KArrowFunctor.singNerveMap (rigidEval_post f I S)
  simp only [KArrowFunctor.singNerveMap_comp, Category.assoc] at h
  simp only [rigidEvalAug, evalAug]
  simpa only [Category.assoc] using h =≫ (discCat.singIso inferInstance).hom

end StableAdams.SectionedFibrationClassification.CBar
