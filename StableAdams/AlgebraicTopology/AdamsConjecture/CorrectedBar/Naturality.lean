module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Map
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the actual corrected bar maps in the input sectioned fibration

For a morphism `f : A ⟶ B` of sectioned `X`-fibrations (`StableAdams.SectionedSmashFibration.Sectioned`):

* `postPE_actP`: postcomposition with `f` commutes with the monoid action on the moving-point spaces;
* **`correctedPE_target`**: `f ∘ Q_d(h, p) = Q'_d(h, f ∘ p)` (the actual corrected coefficients, by
  `rawPE_target` and the action commutation);
* `coefPost f I`: postcomposition as a corrected bar map `B(V_I × H_I^±, M^I × H_I^±, P_I(A)) → … P_I(B)`
  (identity coordinates and labels);
* **`coefTwoSidedBarMap_target`**: `B_B(d) ∘ f_* = f_* ∘ B_A(d)` strictly, as corrected bar maps, and on singular nerves
  (`coefTwoSidedBarMap_target_singNerve`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.PrincipalizationPushforward
open StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable {X : SmashPow.PtSSet.{u}} {A B : Sectioned X} (f : A ⟶ B)

theorem postPE_actP {n : ℕ} (I : Vec n) (g : GK (factors X I))
    (p : PE (factors X I) (sections A.underlying.X n I)) :
    postPE f n I (actP g p) = actP g (postPE f n I p) :=
  StableAdams.PrincipalizationPushforward.PtoNE_injective _ _ rfl

/-- **Naturality of the actual corrected coefficients in the input.** -/
theorem correctedPE_target {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I))
    (p : PE (factors X I) (sections A.underlying.X m I)) :
    correctedPE B.underlying X B.property d I h (postPE f m I p) =
      postPE f n (MonoidGamma.push d I) (correctedPE A.underlying X A.property d I h p) := by
  unfold correctedPE
  rw [rawPE_target, postPE_actP]

/-- **Postcomposition with an input morphism as a corrected bar map.** -/
def coefPost {m : ℕ} (I : Vec m) :
    KCorrK (coordinateAction (selfEqFixedSmash X) (mayGrade I)) (coefAct X I A.underlying)
      (coordinateAction (selfEqFixedSmash X) (mayGrade I)) (coefAct X I B.underlying) where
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

/-- **The actual corrected bar maps are natural in the input sectioned fibration.** -/
theorem coefTwoSidedBarMap_target {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    KCorrK.comp (coefTwoSidedBarMap B.underlying X B.property d I) (coefPost f I) =
      KCorrK.comp (coefPost f (MonoidGamma.push d I)) (coefTwoSidedBarMap A.underlying X A.property d I) :=
  kcorrK_ext rfl rfl (funext fun c => funext fun p => correctedPE_target f d I c.2 p)

theorem coefTwoSidedBarMap_target_singNerve {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    (coefPost f I).functor.singNerveMap ≫ (coefTwoSidedBarMap B.underlying X B.property d I).functor.singNerveMap =
      (coefTwoSidedBarMap A.underlying X A.property d I).functor.singNerveMap ≫
        (coefPost f (MonoidGamma.push d I)).functor.singNerveMap := by
  rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, coefTwoSidedBarMap_target]

end StableAdams.SectionedFibrationClassification.CBar
