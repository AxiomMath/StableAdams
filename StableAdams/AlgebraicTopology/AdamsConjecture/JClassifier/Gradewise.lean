module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.StructureMap
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.ForgettingNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Postcomposition
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.ForgettingGammaNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.PrincipalizationUnitCorrection StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.SectionedSmashFibration.SectionMaps StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : IsSectioned X A)

local notation "Pₘ" => StableAdams.ConnectiveComplexKTheory.ContData.selfEqFixedSmash X

/-- The original rigid coefficient forgetting and inverse-pair coordinate functor. -/
def zeroMayClassifierEnr {n : ℕ} (I : Vec n) :
    KArrowFunctor (rigidBar A X I (zeroRS n)) (rigidK Pₘ (mayGrade I) (zeroRS n)) :=
  (forgetRig X I (β := coefAct X I A) (β' := pointAction _) (coefToPt X I A)
    (fun _ _ ↦ rfl) (zeroRS n)).functor.comp (rigCoordF Pₘ (mayGrade I) (zeroRS n))

/-- The literal forward May leg on every zero-rigid summand. -/
def zeroMayClassifierGrade {n : ℕ} (I : Vec n) :
    (rigidBar A X I (zeroRS n)).singNerve ⟶ ((mayRigSK Pₘ).sec n I).obj (zeroRS n) :=
  (zeroMayClassifierEnr A X I).singNerveMap ≫ (rigHomW Pₘ).φ n I (zeroRS n)

private theorem full_forget_reindex {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    let J := MonoidGamma.push d I
    (coefTwoSidedBarMap A X hA d I).functor.comp (actualForgetEnr X J A) =
      (actualForgetEnr X I A).comp (reindexEnrK (P := StableAdams.ConnectiveComplexKTheory.ContData.selfEqFixedSmash X) d.toFun 0 (mayGrade_push d I)) := by
  intro J
  let R := reindexEnrK (P := StableAdams.ConnectiveComplexKTheory.ContData.selfEqFixedSmash X) d.toFun 0 (mayGrade_push d I)
  refine KCorrK.functor_ext (funext fun o ↦ ?_) (funext fun f ↦ ?_)
  · let c := (show ObCoordT Pₘ (mayGrade I) × _ from o).1
    change fromSp (show ObSp Pₘ (mayGrade J) from
      coordinateObject Pₘ (mayGrade I) (mayGrade J) d.toFun (mayGrade_push d I) c) =
      R.obMap (fromSp (show ObSp Pₘ (mayGrade I) from c))
    rw [coordinateObject_actual, fromSp_toSp]
  · let c := (show ObCoordT Pₘ (mayGrade I) × (_ × _) from f).1
    let l := (show ObCoordT Pₘ (mayGrade I) × (LabCoordT Pₘ (mayGrade I) × _) from f).2.1
    let k := R.morMap (fromMorSp (show MorSp Pₘ (mayGrade I) from (c, l)))
    have h :
        (show MorSp Pₘ (mayGrade J) from
          (coordinateObject Pₘ (mayGrade I) (mayGrade J) d.toFun (mayGrade_push d I) c,
            coordinateLabel Pₘ (mayGrade I) (mayGrade J) d.toFun (mayGrade_push d I) c l)) =
          toMorSp k :=
      Prod.ext (coordinate_source Pₘ (mayGrade I) (mayGrade J) d.toFun
        (mayGrade_push d I) c l).symm rfl
    change fromMorSp (show MorSp Pₘ (mayGrade J) from
      (coordinateObject Pₘ (mayGrade I) (mayGrade J) d.toFun (mayGrade_push d I) c,
        coordinateLabel Pₘ (mayGrade I) (mayGrade J) d.toFun (mayGrade_push d I) c l)) = k
    rw [h, fromMorSp_toMorSp]

private theorem zero_forget_include {n : ℕ} (I : Vec n) :
    (zeroMayClassifierEnr A X I).singNerveMap ≫ rigidEmbE Pₘ (mayGrade I) (zeroRS n) =
      (insBar A X I (zeroRS n)).functor.singNerveMap ≫ (actualForgetEnr X I A).singNerveMap := by
  let incl := StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub.inclF (A := enrK Pₘ (mayGrade I))
    (rigidObSet Pₘ (mayGrade I) (zeroRS n))
    (cg_of_homeo (rigidObHomeo Pₘ (mayGrade I) (zeroRS n)))
    (cg_of_homeo (rigidMorHomeo₂ Pₘ (mayGrade I) (zeroRS n)))
  change _ ≫ incl.singNerveMap = _
  rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp]
  exact congrArg KArrowFunctor.singNerveMap
    (KCorrK.functor_ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))

/-- The actual zero-rigid operator preserves the original classifier in every transported grade. -/
theorem zero_may_classifier_grade_natural {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    let J := MonoidGamma.push d I
    zeroRigidBarMap A X hA d I ≫ zeroMayClassifierGrade A X J =
      zeroMayClassifierGrade A X I ≫ SectionMaps.baseAct (mayRigSK Pₘ) d I := by
  intro J
  let jI := (zeroMayClassifierEnr A X I).singNerveMap
  let jJ := (zeroMayClassifierEnr A X J).singNerveMap
  let b := SectionMaps.baseAct (mayRigSKE Pₘ) d I
  let eI := rigidEmbE Pₘ (mayGrade I) (zeroRS m)
  let eJ := rigidEmbE Pₘ (mayGrade J) (zeroRS n)
  let r := (reindexEnrK (P := StableAdams.ConnectiveComplexKTheory.ContData.selfEqFixedSmash X) d.toFun 0 (mayGrade_push d I)).singNerveMap
  have hb : b ≫ eJ = eI ≫ r := by
    change (mayLiftE Pₘ d I (zeroRS m) ≫
        (rigidSingDiagramE Pₘ (mayGrade J)).map (RigidSubset.incl (image_zero_le d I))) ≫
        rigidEmbE Pₘ (mayGrade J) (zeroRS n) = eI ≫ r
    rw [Category.assoc, rigidEmbE_incl]
    exact reindex_rigidEmbE d.toFun 0 (zeroRS m)
  have hfull := congrArg KArrowFunctor.singNerveMap (full_forget_reindex A X hA d I)
  simp only [KArrowFunctor.singNerveMap_comp] at hfull
  have h : zeroRigidBarMap A X hA d I ≫ jJ = jI ≫ b := by
    haveI : Mono eJ := mono_rigidEmbE _
    apply (cancel_mono eJ).1
    calc
      (zeroRigidBarMap A X hA d I ≫ jJ) ≫ eJ =
          zeroRigidBarMap A X hA d I ≫ ((insBar A X J (zeroRS n)).functor.singNerveMap ≫
            (actualForgetEnr X J A).singNerveMap) := by
        rw [Category.assoc, show jJ ≫ eJ = _ from zero_forget_include A X J]
      _ = ((insBar A X I (zeroRS m)).functor.singNerveMap ≫
          (actualForgetEnr X I A).singNerveMap) ≫ r := by
        rw [← Category.assoc, zeroRigidBarMap_ins, Category.assoc, hfull, Category.assoc]
      _ = (jI ≫ b) ≫ eJ := by
        rw [← zero_forget_include A X I, Category.assoc, ← hb, ← Category.assoc]
  unfold zeroMayClassifierGrade
  rw [← Category.assoc, h, Category.assoc, ← baseAct_natural (mayRigSKE Pₘ) d I (rigHomW Pₘ),
    ← Category.assoc]

/-- Postcomposition on the coefficients fixes the literal original rigid classifier. -/
theorem zero_may_classifier_grade_post {A' : Sectioned X} (a : A' ⟶ A') {n : ℕ} (I : Vec n) :
    (rigPost a I (zeroRS n)).functor.singNerveMap ≫ zeroMayClassifierGrade A'.underlying X I =
      zeroMayClassifierGrade A'.underlying X I := by
  let post := (rigPost a I (zeroRS n)).functor.singNerveMap
  let forget := (actualForgetNat X I A'.underlying).app (zeroRS n)
  let coord := (rigCoordF Pₘ (mayGrade I) (zeroRS n)).singNerveMap
  let forward := (rigHomW Pₘ).φ n I (zeroRS n)
  have happ : (rigidPostNat a I ≫ actualForgetNat X I A'.underlying).app (zeroRS n) =
      forget :=
    congrArg (fun τ ↦ τ.app (zeroRS n)) (forgetNat_post a I)
  have h : post ≫ forget = forget := by
    change post ≫ forget = forget at happ
    exact happ
  simp only [zeroMayClassifierGrade, zeroMayClassifierEnr, KArrowFunctor.singNerveMap_comp]
  change post ≫ ((forget ≫ coord) ≫ forward) = (forget ≫ coord) ≫ forward
  calc
    _ = post ≫ (forget ≫ (coord ≫ forward)) :=
      congrArg (post ≫ ·) (Category.assoc forget coord forward)
    _ = (post ≫ forget) ≫ (coord ≫ forward) :=
      (Category.assoc post forget (coord ≫ forward)).symm
    _ = forget ≫ (coord ≫ forward) := congrArg (· ≫ (coord ≫ forward)) h
    _ = _ := (Category.assoc forget coord forward).symm

end StableAdams.SectionedFibrationClassification.CBar
