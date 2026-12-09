module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.AdamsInvariance
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.Gradewise
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.ForgettingGammaNaturality

@[expose] public section

/-!
# The strict RF-to-May classifier is natural in the sectioned source

Kitchloo, proof of Theorem 5.12 ("From our construction,
it is clear that `J(1)` is equivalent to the unstable `p`-local `J`-homomorphism …").

`original_rf_may_classifier_adams` proves that the corrected-bar May classifier is fixed by the
Adams *endomorphism* of one sectioned RF object. The argument never uses that source and target
coincide. This file records the same statement for an arbitrary morphism of sectioned objects
with a common fibre model `X`:

* `zero_may_classifier_grade_post_hom`: the grade-wise classifier of the target, precomposed with
  postcomposition by `f : A₀ ⟶ B₀`, is the grade-wise classifier of the source;
* `zeroRigidBarDiagramPost`: the induced strict map of corrected zero-bar diagrams;
* `corrected_zero_evaluation_post_hom`: it lies over `zeroNat f` under the corrected evaluation;
* `rfZeroRigidBarGammaPost`, `original_rf_zero_gamma_eval_post`, `original_rf_may_classifier_post`:
  the Γ-space forms for two RF sources.

It is used to move
`rfZeroRigidBarMayClassifier` along each strict rung of the marked ladder between the fracture
pullback and the `p`-localized topological row. No comparison with a rung is asserted here.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU

open StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KCK StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.BlockQuotientDescent
open Opposite StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.MayGamma
open CategoryTheory.Limits
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.PrincipalizationUnitCorrection StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.ForwardMay

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace StableAdams.SectionedFibrationClassification.CBar

section SectionedHom

variable {X : SmashPow.PtSSet.{1}} {A₀ B₀ : Sectioned X} (f : A₀ ⟶ B₀)

local notation "RA" => A₀.underlying
local notation "RB" => B₀.underlying
local notation "hA" => A₀.property
local notation "hB" => B₀.property
local notation "Pₘ" => StableAdams.ConnectiveComplexKTheory.ContData.selfEqFixedSmash X
local notation "SR" => (SSet.toTop ⋙ TopCat.toSSet)
local notation "U" => PtSSet.toSSet
local notation "f₀" => RigSHom.zeroNat (show RigSHom (RA).X (RB).X from f.val)

/-- Postcomposition by any morphism of sectioned objects carries the target's grade-wise rigid
classifier to the source's. -/
theorem zero_may_classifier_grade_post_hom {n : ℕ} (I : Vec n) :
    (rigPost f I (zeroRS n)).functor.singNerveMap ≫ zeroMayClassifierGrade RB X I =
      zeroMayClassifierGrade RA X I := by
  let post := (rigPost f I (zeroRS n)).functor.singNerveMap
  let forgetA := (actualForgetNat X I RA).app (zeroRS n)
  let forgetB := (actualForgetNat X I RB).app (zeroRS n)
  let coord := (rigCoordF Pₘ (mayGrade I) (zeroRS n)).singNerveMap
  let forward := (rigHomW Pₘ).φ n I (zeroRS n)
  have happ : (rigidPostNat f I ≫ actualForgetNat X I RB).app (zeroRS n) = forgetA :=
    congrArg (fun τ ↦ τ.app (zeroRS n)) (forgetNat_post f I)
  have h : post ≫ forgetB = forgetA := by
    change post ≫ forgetB = forgetA at happ
    exact happ
  simp only [zeroMayClassifierGrade, zeroMayClassifierEnr, KArrowFunctor.singNerveMap_comp]
  change post ≫ ((forgetB ≫ coord) ≫ forward) = (forgetA ≫ coord) ≫ forward
  calc
    _ = post ≫ (forgetB ≫ (coord ≫ forward)) :=
      congrArg (post ≫ ·) (Category.assoc forgetB coord forward)
    _ = (post ≫ forgetB) ≫ (coord ≫ forward) :=
      (Category.assoc post forgetB (coord ≫ forward)).symm
    _ = forgetA ≫ (coord ≫ forward) := congrArg (· ≫ (coord ≫ forward)) h
    _ = _ := (Category.assoc forgetA coord forward).symm

/-- Postcomposition commutes with the corrected zero-bar operators of source and target. -/
theorem zeroRigidBarMap_post_hom {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    (rigPost f I (zeroRS m)).functor.singNerveMap ≫ zeroRigidBarMap RB X hB d I =
      zeroRigidBarMap RA X hA d I ≫
        (rigPost f (MonoidGamma.push d I) (zeroRS n)).functor.singNerveMap := by
  let J := MonoidGamma.push d I
  have hIns : (rigPost f I (zeroRS m)).functor.singNerveMap ≫
        (insBar RB X I (zeroRS m)).functor.singNerveMap =
      (insBar RA X I (zeroRS m)).functor.singNerveMap ≫ (coefPost f I).functor.singNerveMap := by
    rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, rigPost_ins]
  have hMid : (coefPost f I).functor.singNerveMap ≫ (coefTwoSidedBarMap RB X hB d I).functor.singNerveMap =
      (coefTwoSidedBarMap RA X hA d I).functor.singNerveMap ≫ (coefPost f J).functor.singNerveMap :=
    coefTwoSidedBarMap_target_singNerve f d I
  have hProj : (coefPost f J).functor.singNerveMap ≫
        (projBar RB X J (zeroRS n)).functor.singNerveMap =
      (projBar RA X J (zeroRS n)).functor.singNerveMap ≫
        (rigPost f J (zeroRS n)).functor.singNerveMap := by
    rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, rigPost_proj]
  let iA := (insBar RA X I (zeroRS m)).functor.singNerveMap
  let iB := (insBar RB X I (zeroRS m)).functor.singNerveMap
  let jA := (coefTwoSidedBarMap RA X hA d I).functor.singNerveMap
  let jB := (coefTwoSidedBarMap RB X hB d I).functor.singNerveMap
  let kA := (projBar RA X J (zeroRS n)).functor.singNerveMap
  let kB := (projBar RB X J (zeroRS n)).functor.singNerveMap
  let r := (rigPost f I (zeroRS m)).functor.singNerveMap
  let r' := (rigPost f J (zeroRS n)).functor.singNerveMap
  let c := (coefPost f I).functor.singNerveMap
  let c' := (coefPost f J).functor.singNerveMap
  change r ≫ (iB ≫ jB ≫ kB) = (iA ≫ jA ≫ kA) ≫ r'
  calc
    r ≫ (iB ≫ jB ≫ kB) = (r ≫ iB) ≫ (jB ≫ kB) := (Category.assoc r iB (jB ≫ kB)).symm
    _ = (iA ≫ c) ≫ (jB ≫ kB) := congrArg (· ≫ (jB ≫ kB)) hIns
    _ = iA ≫ ((c ≫ jB) ≫ kB) := by simp only [Category.assoc]
    _ = iA ≫ ((jA ≫ c') ≫ kB) := congrArg (fun t ↦ iA ≫ (t ≫ kB)) hMid
    _ = iA ≫ (jA ≫ (c' ≫ kB)) := by simp only [Category.assoc]
    _ = iA ≫ (jA ≫ (kA ≫ r')) := congrArg (fun t ↦ iA ≫ (jA ≫ t)) hProj
    _ = (iA ≫ jA ≫ kA) ≫ r' := by simp only [Category.assoc]

private abbrev rigidSummandOf (R : Sectioned X) (n : ℕ) (I : Vec n) :=
  (rigidBar R.underlying X I (zeroRS n)).singNerve

open private gradeSigmaMap gradeSigmaMap_comp from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum

private def gradePostHom (n : ℕ) : zeroRigidBarGradeSum RA X n ⟶ zeroRigidBarGradeSum RB X n :=
  gradeSigmaMap (rigidSummandOf A₀ n) (rigidSummandOf B₀ n) id
    (fun I ↦ (rigPost f I (zeroRS n)).functor.singNerveMap)

/-- Strict postcomposition between the corrected zero-bar diagrams of two sectioned objects. -/
def zeroRigidBarDiagramPost : zeroRigidBarDiagram RA X hA ⟶ zeroRigidBarDiagram RB X hB where
  app Y := gradePostHom f Y.n
  naturality Y Z d := by
    let FA := rigidSummandOf A₀ Y.n
    let FB := rigidSummandOf B₀ Y.n
    let HA := rigidSummandOf A₀ Z.n
    let HB := rigidSummandOf B₀ Z.n
    let push : Vec Y.n → Vec Z.n := MonoidGamma.push d
    let branchA (I : Vec Y.n) : FA I ⟶ HA (push I) := zeroRigidBarMap RA X hA d I
    let branchB (I : Vec Y.n) : FB I ⟶ HB (push I) := zeroRigidBarMap RB X hB d I
    let first (I : Vec Y.n) : FA I ⟶ FB I :=
      (rigPost f I (zeroRS Y.n)).functor.singNerveMap
    let last (J : Vec Z.n) : HA J ⟶ HB J :=
      (rigPost f J (zeroRS Z.n)).functor.singNerveMap
    let composite (I : Vec Y.n) : FA I ⟶ HB (push I) := branchA I ≫ last (push I)
    have left := gradeSigmaMap_comp FA HA HB push id push branchA last composite (fun _ ↦ rfl)
      (fun _ ↦ (Category.comp_id _).symm)
    have right := gradeSigmaMap_comp FA FB HB id push push first branchB composite (fun _ ↦ rfl)
      (fun I ↦ (zeroRigidBarMap_post_hom f d I).trans (Category.comp_id _).symm)
    exact left.symm.trans right

theorem zeroRigidBarDiagramPost_app_grade (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ)
    (I : Vec Y.n) (x : ((rigidBar RA X I (zeroRS Y.n)).singNerve).obj K) :
    ((zeroRigidBarDiagramPost f).app Y).app K ⟨I, x⟩ =
      ⟨I, (rigPost f I (zeroRS Y.n)).functor.singNerveMap.app K x⟩ := rfl

private theorem sectionInclusion_val_of (R : RigSObj.{1}) (n : ℕ) (I : Vec n)
    (K : SimplexCategoryᵒᵖ) (x : (((R).X.sec n I).obj (zeroRS n)).obj K) :
    ((zeroCoefficientTargetInclusion R n I).app K x).val =
      (((R).X.emb n I (zeroRS n)).app K x).val := by
  change (R).X.zeroProjVal n K (((R).X.emb n I (zeroRS n)).app K x).val = _
  exact (R).X.zeroProjVal_of_inZero n K ⟨I, x, rfl⟩

private theorem sectionInclusion_post_hom (n : ℕ) (I : Vec n) :
    (f.val).φ n I (zeroRS n) ≫ zeroCoefficientTargetInclusion RB n I =
      zeroCoefficientTargetInclusion RA n I ≫ (U).map ((f₀).hom.app (FinPt.of n)) := by
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  change ((zeroCoefficientTargetInclusion RB n I).app K (((f.val).φ n I (zeroRS n)).app K x)).val =
    (((f.val).base.f.hom.app (FinPt.of n)).app K).toFun
      ((zeroCoefficientTargetInclusion RA n I).app K x).val
  rw [sectionInclusion_val_of, sectionInclusion_val_of]
  exact congrArg Subtype.val (RigS.appEq ((f.val).φ_emb n I (zeroRS n)) K x)

/-- The corrected evaluations of source and target intertwine postcomposition with the literal
zero-section map of `f`. -/
theorem corrected_zero_evaluation_post_hom :
    zeroRigidBarDiagramPost f ≫ zeroRigidBarEvaluation RB X hB =
      zeroRigidBarEvaluation RA X hA ≫ Functor.whiskerRight (f₀).hom (U ⋙ SR) := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨I, x⟩
  have he := NatTrans.congr_app (rigidEvalNat_post f I) (zeroRS Y.n)
  change (rigPost f I (zeroRS Y.n)).functor.singNerveMap ≫ rigidEvalAug RB X I (zeroRS Y.n) =
    rigidEvalAug RA X I (zeroRS Y.n) ≫ (SR).map ((f.val).φ Y.n I (zeroRS Y.n)) at he
  have h :
      (rigPost f I (zeroRS Y.n)).functor.singNerveMap ≫ zeroRigidBarEvalPiece RB X Y.n I =
        zeroRigidBarEvalPiece RA X Y.n I ≫ (SR).map ((U).map ((f₀).hom.app Y)) := by
    unfold zeroRigidBarEvalPiece
    rw [← Category.assoc, he, Category.assoc, ← (SR).map_comp,
      sectionInclusion_post_hom f Y.n I,
      (SR).map_comp, Category.assoc]
  change (zeroRigidBarEvalPiece RB X Y.n I).app K
      ((rigPost f I (zeroRS Y.n)).functor.singNerveMap.app K x) =
    ((SR).map ((U).map ((f₀).hom.app Y))).app K ((zeroRigidBarEvalPiece RA X Y.n I).app K x)
  exact RigS.appEq h K x

end SectionedHom

section RFSources

variable {Bpre Bpre' : RigSObj.{1}} (g : Bpre ⟶ Bpre') (X : SmashPow.PtSSet.{1})
  (hR : IsSectioned X (Constr.RF.obj Bpre)) (hR' : IsSectioned X (Constr.RF.obj Bpre'))
  (hg : RigSObj.IsEquiv (Constr.RF.map g))

local notation "R" => Constr.RF.obj Bpre
local notation "R'" => Constr.RF.obj Bpre'
local notation "U" => PtSSet.toSSet
local notation "g₀" => RigSHom.zeroNat (show RigSHom (R).X (R').X from Constr.RF.map g)
local notation "Ymay" => mayRigSObjK (selfEqFixedSmash X)

open private liftEvaluation from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation

/-- The strict map of corrected zero-bar Γ-spaces induced by a map of sources. -/
def rfZeroRigidBarGammaPost :
    rfZeroRigidBarGamma Bpre X hR ⟶ rfZeroRigidBarGamma Bpre' X hR' := by
  let S : Sectioned X := ⟨R, hR⟩
  let S' : Sectioned X := ⟨R', hR'⟩
  let f : S ⟶ S' := StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence (Constr.RF.map g) hg
  let F := rfZeroRigidBarGamma Bpre X hR
  let F' := rfZeroRigidBarGamma Bpre' X hR'
  let op : F.obj ⋙ PtSSet.toSSet ⟶ F'.obj ⋙ PtSSet.toSSet :=
    zeroRigidBarDiagramPost (A₀ := S) (B₀ := S') f
  exact ObjectProperty.homMk (liftEvaluation op F'.property)

/-- The singular replacement of the literal zero-section map. -/
def originalRFSingularZeroPost : SgB (R).X.zeroGamma ⟶ SgB (R').X.zeroGamma :=
  ObjectProperty.homMk (Functor.whiskerRight (g₀).hom sgF)

/-- The corrected-bar evaluations intertwine the induced map with the literal zero-section map. -/
theorem original_rf_zero_gamma_eval_post :
    rfZeroRigidBarGammaPost g X hR hR' hg ≫ rfZeroRigidBarGammaEval Bpre' X hR' =
      rfZeroRigidBarGammaEval Bpre X hR ≫ originalRFSingularZeroPost g := by
  let S : Sectioned X := ⟨R, hR⟩
  let S' : Sectioned X := ⟨R', hR'⟩
  let f : S ⟶ S' := StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence (Constr.RF.map g) hg
  have hs := corrected_zero_evaluation_post_hom (A₀ := S) (B₀ := S') f
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y ↦ ext_of_toSSet ?_)
  change (U).map (liftHom _ _ ≫ liftHom _ _) = (U).map (liftHom _ _ ≫ sgF.map ((g₀).hom.app Y))
  simp only [Functor.map_comp, toSSet_map_liftHom]
  exact NatTrans.congr_app hs Y

/-- The induced map of corrected zero-bar Γ-spaces preserves the strict May classifier. -/
theorem original_rf_may_classifier_post :
    rfZeroRigidBarGammaPost g X hR hR' hg ≫ rfZeroRigidBarMayClassifier Bpre' X hR' =
      rfZeroRigidBarMayClassifier Bpre X hR := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y ↦ ext_of_toSSet ?_)
  change PtSSet.toSSet.map (liftHom _ _ ≫ liftHom _ _) = PtSSet.toSSet.map (liftHom _ _)
  simp only [Functor.map_comp, toSSet_map_liftHom]
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨grade, x⟩
  let S : Sectioned X := ⟨R, hR⟩
  let S' : Sectioned X := ⟨R', hR'⟩
  let f : S ⟶ S' := StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence (Constr.RF.map g) hg
  have h := congrArg (· ≫ zeroCoefficientTargetInclusion Ymay Y.n grade)
    (zero_may_classifier_grade_post_hom (A₀ := S) (B₀ := S') f grade)
  exact RigS.appEq ((Category.assoc _ _ _).symm.trans h) K x

end RFSources

end StableAdams.SectionedFibrationClassification.CBar
