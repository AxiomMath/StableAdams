module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.CoefficientComposition
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Map
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict functoriality of the actual corrected bar maps

* `coefTwoSidedBarMapTo d I K hK`: the actual corrected bar map `B(d) : B_I → B_K` for any target grade `K` with `d_* I = K`
  (object map `coordinateObject`, labels `coordinateLabel`, coefficients `peCast hK ∘ correctedPE`);
  `coefTwoSidedBarMapTo_rfl`: at `K = d_* I` it is `coefTwoSidedBarMap d I`;
* **`coefTwoSidedBarMap_comp`**: `B(e) ∘ B(d) = B(d ≫ e)` strictly, as corrected bar maps, with target grade
  `e_*(d_* I) = (d ≫ e)_* I` (`push_comp`);
* **`coefTwoSidedBarMap_id`**: `B(𝟙) = id` (`push_id`);
* `coefTwoSidedBarMap_singNerve_comp`, `coefTwoSidedBarMap_singNerve_id`: the same for the singular nerves of the
  two-sided bars.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A)

theorem kcorrK_ext {X₁ G₁ Y₁ X₂ G₂ Y₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace G₁] [Monoid G₁]
    [TopologicalSpace Y₁] [TopologicalSpace X₂] [TopologicalSpace G₂] [Monoid G₂] [TopologicalSpace Y₂]
    {α : KRightAction X₁ G₁} {β : KLeftAction G₁ Y₁} {α' : KRightAction X₂ G₂} {β' : KLeftAction G₂ Y₂}
    {D D' : KCorrK α β α' β'} (h1 : D.φ = D'.φ) (h2 : D.ψ = D'.ψ) (h3 : D.Q = D'.Q) : D = D' := by
  cases D; cases D'; cases h1; cases h2; cases h3; rfl

theorem peCast_symm {k : ℕ} {K K' : Vec k} (hK : K' = K) (q : PE (factors X K) (sections A.X k K)) :
    peCast A X hK (peCast A X hK.symm q) = q := by
  subst hK; rfl

/-- **The actual corrected bar map to an arbitrary target grade `K = d_* I`.** -/
def coefTwoSidedBarMapTo {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (K : Vec n)
    (hK : MonoidGamma.push d I = K) :
    KCorrK (coordinateAction (selfEqFixedSmash X) (mayGrade I)) (coefAct X I A)
      (coordinateAction (selfEqFixedSmash X) (mayGrade K)) (coefAct X K A) where
  φ c := coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade K) d.toFun
    ((mayGrade_push d I).trans (congrArg mayGrade hK)) c
  ψ c l := coordinateLabel (selfEqFixedSmash X) (mayGrade I) (mayGrade K) d.toFun
    ((mayGrade_push d I).trans (congrArg mayGrade hK)) c l
  Q c p := peCast A X hK (correctedPE A X hA d I c.2 p)
  continuous_φ := by subst hK; exact (coefTwoSidedBarMap A X hA d I).continuous_φ
  continuous_ψ := by subst hK; exact (coefTwoSidedBarMap A X hA d I).continuous_ψ
  continuous_Q := by subst hK; exact (coefTwoSidedBarMap A X hA d I).continuous_Q
  endpoint c l := by subst hK; exact (coefTwoSidedBarMap A X hA d I).endpoint c l
  label_one c := by subst hK; exact (coefTwoSidedBarMap A X hA d I).label_one c
  cocycle c l k := by subst hK; exact (coefTwoSidedBarMap A X hA d I).cocycle c l k
  lastFace c l p := by subst hK; exact (coefTwoSidedBarMap A X hA d I).lastFace c l p

theorem coefTwoSidedBarMapTo_rfl {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    coefTwoSidedBarMapTo A X hA d I (MonoidGamma.push d I) rfl = coefTwoSidedBarMap A X hA d I := rfl

/-- The coordinate reindex maps compose (objects). -/
theorem coordinateObject_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k)
    (I : Vec m) (c : ObCoordT (selfEqFixedSmash X) (mayGrade I)) :
    coordinateObject (selfEqFixedSmash X) (mayGrade (MonoidGamma.push d I))
        (mayGrade (MonoidGamma.push e (MonoidGamma.push d I))) e.toFun (mayGrade_push e (MonoidGamma.push d I))
        (coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c) =
      coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push e (MonoidGamma.push d I)))
        (d ≫ e).toFun ((mayGrade_push (d ≫ e) I).trans (congrArg mayGrade (MonoidGamma.push_comp d e I))) c :=
  (coordinateGammaOb_comp (selfEqFixedSmash X) (gradedMap d I) (gradedMap e (MonoidGamma.push d I))
    (show ObSp _ _ from c)).symm

/-- The coordinate reindex maps compose (arrows). -/
theorem coordinateMor_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k)
    (I : Vec m) (c : ObCoordT (selfEqFixedSmash X) (mayGrade I)) (l : LabCoordT (selfEqFixedSmash X) (mayGrade I)) :
    (reindexCoordinates (selfEqFixedSmash X) (mayGrade (MonoidGamma.push d I))
        (mayGrade (MonoidGamma.push e (MonoidGamma.push d I))) e.toFun (mayGrade_push e (MonoidGamma.push d I))).morMap
        ((reindexCoordinates (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I)).morMap (show MorSp _ _ from (c, l))) =
      (reindexCoordinates (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push e (MonoidGamma.push d I)))
        (d ≫ e).toFun ((mayGrade_push (d ≫ e) I).trans (congrArg mayGrade (MonoidGamma.push_comp d e I)))).morMap
        (show MorSp _ _ from (c, l)) :=
  (coordinateGammaMor_comp (selfEqFixedSmash X) (gradedMap d I) (gradedMap e (MonoidGamma.push d I))
    (show MorSp _ _ from (c, l))).symm

/-- **Strict composition of the actual corrected bar maps.** -/
theorem coefTwoSidedBarMap_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m) :
    KCorrK.comp (coefTwoSidedBarMap A X hA e (MonoidGamma.push d I)) (coefTwoSidedBarMap A X hA d I) =
      coefTwoSidedBarMapTo A X hA (d ≫ e) I (MonoidGamma.push e (MonoidGamma.push d I)) (MonoidGamma.push_comp d e I) := by
  refine kcorrK_ext (funext fun c => coordinateObject_comp X d e I c) (funext fun c => funext fun l => ?_)
    (funext fun c => funext fun p => ?_)
  · have hm := coordinateMor_comp X d e I c l
    have hs := coordinate_source (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I) c l
    have hpair : (show ObCoordT _ _ × LabCoordT _ _ from
        (reindexCoordinates (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I)).morMap (show MorSp _ _ from (c, l))) =
        (coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c,
         coordinateLabel (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c l) := Prod.ext hs rfl
    have h2 := congrArg (fun z : MorSp _ _ => (show ObCoordT _ _ × LabCoordT _ _ from z).2) hm
    change (show ObCoordT _ _ × LabCoordT _ _ from (reindexCoordinates (selfEqFixedSmash X)
      (mayGrade (MonoidGamma.push d I)) (mayGrade (MonoidGamma.push e (MonoidGamma.push d I))) e.toFun
      (mayGrade_push e (MonoidGamma.push d I))).morMap (show MorSp _ _ from
        (coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c,
         coordinateLabel (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c l))).2 = _
    rw [← hpair]
    exact h2
  · change correctedPE A X hA e (MonoidGamma.push d I)
        (coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c).2 (correctedPE A X hA d I c.2 p) = _
    rw [higherReindex_actual]
    exact correctedPE_comp A X hA d e I c.2 p

/-- **The actual corrected bar map of the identity is the identity.** -/
theorem coefTwoSidedBarMap_id {m : ℕ} (I : Vec m) :
    coefTwoSidedBarMapTo A X hA (𝟙 (FinPt.of m)) I I (MonoidGamma.push_id I) =
      KCorrK.idData (coordinateAction (selfEqFixedSmash X) (mayGrade I)) (coefAct X I A) := by
  refine kcorrK_ext (funext fun c => ?_) (funext fun c => funext fun l => ?_) (funext fun c => funext fun p => ?_)
  · exact coordinateGammaOb_id (selfEqFixedSmash X) (gradedObject I) (show ObSp _ _ from c)
  · exact congrArg (fun z : MorSp _ _ => (show ObCoordT _ _ × LabCoordT _ _ from z).2)
      (coordinateGammaMor_id (selfEqFixedSmash X) (gradedObject I) (show MorSp _ _ from (c, l)))
  · change peCast A X (MonoidGamma.push_id I) (correctedPE A X hA (𝟙 (FinPt.of m)) I c.2 p) = p
    rw [correctedPE_id]
    exact peCast_symm A X (MonoidGamma.push_id I) p

/-- **Strict composition on singular two-sided bars.** -/
theorem coefTwoSidedBarMap_singNerve_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k)
    (I : Vec m) :
    (coefTwoSidedBarMap A X hA d I).functor.singNerveMap ≫ (coefTwoSidedBarMap A X hA e (MonoidGamma.push d I)).functor.singNerveMap =
      (coefTwoSidedBarMapTo A X hA (d ≫ e) I (MonoidGamma.push e (MonoidGamma.push d I))
        (MonoidGamma.push_comp d e I)).functor.singNerveMap := by
  rw [← KCorrK.singNerveMap_comp_corr, coefTwoSidedBarMap_comp]

theorem coefTwoSidedBarMap_singNerve_id {m : ℕ} (I : Vec m) :
    (coefTwoSidedBarMapTo A X hA (𝟙 (FinPt.of m)) I I (MonoidGamma.push_id I)).functor.singNerveMap = 𝟙 _ := by
  rw [coefTwoSidedBarMap_id, KCorrK.singNerveMap_id_corr]

end StableAdams.SectionedFibrationClassification.CBar
