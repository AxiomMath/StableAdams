module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizer
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationWeakEquivalence
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Reduced
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.ConnectedCover
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.EquivalenceInvariance
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Special
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMapWeakEquivalence
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Hypotheses
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.ForgettingOverZeroSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.DiagramPostcomposition

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare.TeichFrob
open StableAdams.ArithmeticFractureSquare.PointNerve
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

section StrictAction

variable {X : SmashPow.PtSSet.{1}} (A₀ : Sectioned X) (a₀ : A₀ ⟶ A₀)

local notation "a" => a₀
local notation "R" => A₀.underlying
local notation "hR" => A₀.property
local notation "B" => zeroRigidBarDiagram R X hR

private theorem zeroRigidBarMap_post_rf {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) :
    (rigPost a I (zeroRS m)).functor.singNerveMap ≫ zeroRigidBarMap R X hR d I =
      zeroRigidBarMap R X hR d I ≫
        (rigPost a (MonoidGamma.push d I) (zeroRS n)).functor.singNerveMap := by
  let J := MonoidGamma.push d I
  have hIns : (rigPost a I (zeroRS m)).functor.singNerveMap ≫
        (insBar R X I (zeroRS m)).functor.singNerveMap =
      (insBar R X I (zeroRS m)).functor.singNerveMap ≫ (coefPost a I).functor.singNerveMap := by
    rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, rigPost_ins]
  have hMid : (coefPost a I).functor.singNerveMap ≫ (coefTwoSidedBarMap R X hR d I).functor.singNerveMap =
      (coefTwoSidedBarMap R X hR d I).functor.singNerveMap ≫ (coefPost a J).functor.singNerveMap := by
    exact coefTwoSidedBarMap_target_singNerve a d I
  have hProj : (coefPost a J).functor.singNerveMap ≫
        (projBar R X J (zeroRS n)).functor.singNerveMap =
      (projBar R X J (zeroRS n)).functor.singNerveMap ≫
        (rigPost a J (zeroRS n)).functor.singNerveMap := by
    rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, rigPost_proj]
  let i := (insBar R X I (zeroRS m)).functor.singNerveMap
  let j := (coefTwoSidedBarMap R X hR d I).functor.singNerveMap
  let k := (projBar R X J (zeroRS n)).functor.singNerveMap
  calc
    _ = ((rigPost a I (zeroRS m)).functor.singNerveMap ≫ i) ≫ (j ≫ k) := by
      simp only [zeroRigidBarMap, Category.assoc, i, j, k, J]
    _ = i ≫ (((coefPost a I).functor.singNerveMap ≫ j) ≫ k) := by
      change (_ ≫ (insBar R X I (zeroRS m)).functor.singNerveMap) ≫ _ = _
      rw [hIns]
      simp only [Category.assoc, i]
    _ = i ≫ (j ≫ ((coefPost a J).functor.singNerveMap ≫ k)) := by
      change i ≫ (((coefPost a I).functor.singNerveMap ≫
        (coefTwoSidedBarMap R X hR d I).functor.singNerveMap) ≫ k) = _
      rw [hMid]
      simp only [Category.assoc, j]
    _ = _ := by
      change i ≫ (j ≫ ((coefPost a J).functor.singNerveMap ≫
        (projBar R X J (zeroRS n)).functor.singNerveMap)) = _
      rw [hProj]
      simp only [zeroRigidBarMap, Category.assoc, i, j, J]

private abbrev rigidSummand (n : ℕ) (I : Vec n) :=
  (rigidBar R X I (zeroRS n)).singNerve

open private gradeSigmaMap gradeSigmaMap_comp from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum

private def gradePost (n : ℕ) : zeroRigidBarGradeSum R X n ⟶ zeroRigidBarGradeSum R X n :=
  gradeSigmaMap (rigidSummand A₀ n) (rigidSummand A₀ n) id
    (fun I ↦ (rigPost a I (zeroRS n)).functor.singNerveMap)

/-- Strict postcomposition on the warm zero-support grade sum. -/
def zeroRigidBarDiagramAdams : B ⟶ B where
  app Y := gradePost A₀ a₀ Y.n
  naturality Y Z d := by
    let F := rigidSummand A₀ Y.n
    let H := rigidSummand A₀ Z.n
    let push : Vec Y.n → Vec Z.n := MonoidGamma.push d
    let branch (I : Vec Y.n) : F I ⟶ H (push I) := zeroRigidBarMap R X hR d I
    let first (I : Vec Y.n) : F I ⟶ F I :=
      (rigPost a I (zeroRS Y.n)).functor.singNerveMap
    let last (J : Vec Z.n) : H J ⟶ H J :=
      (rigPost a J (zeroRS Z.n)).functor.singNerveMap
    let composite (I : Vec Y.n) : F I ⟶ H (push I) := branch I ≫ last (push I)
    have left := gradeSigmaMap_comp F H H push id push branch last composite (fun _ ↦ rfl)
      (fun _ ↦ (Category.comp_id _).symm)
    have right := gradeSigmaMap_comp F F H id push push first branch composite (fun _ ↦ rfl)
      (fun I ↦ (zeroRigidBarMap_post_rf A₀ a₀ d I).trans (Category.comp_id _).symm)
    exact left.symm.trans right

local notation "f₀" => RigSHom.zeroNat (show RigSHom (R).X (R).X from a₀.val)
local notation "SR" => (SSet.toTop ⋙ TopCat.toSSet)
local notation "U" => PtSSet.toSSet

private theorem sectionInclusion_val (n : ℕ) (I : Vec n) (K : SimplexCategoryᵒᵖ)
    (x : (((R).X.sec n I).obj (zeroRS n)).obj K) :
    ((zeroCoefficientTargetInclusion R n I).app K x).val =
      (((R).X.emb n I (zeroRS n)).app K x).val := by
  change (R).X.zeroProjVal n K (((R).X.emb n I (zeroRS n)).app K x).val = _
  exact (R).X.zeroProjVal_of_inZero n K ⟨I, x, rfl⟩

private theorem sectionInclusion_post (n : ℕ) (I : Vec n) :
    (a₀.val).φ n I (zeroRS n) ≫ zeroCoefficientTargetInclusion R n I =
      zeroCoefficientTargetInclusion R n I ≫ (U).map ((f₀).hom.app (FinPt.of n)) := by
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  change ((zeroCoefficientTargetInclusion R n I).app K (((a₀.val).φ n I (zeroRS n)).app K x)).val =
    (((a₀.val).base.f.hom.app (FinPt.of n)).app K).toFun ((zeroCoefficientTargetInclusion R n I).app K x).val
  rw [sectionInclusion_val, sectionInclusion_val]
  exact congrArg Subtype.val (RigS.appEq ((a₀.val).φ_emb n I (zeroRS n)) K x)

/-- The actual warm forward evaluation intertwines the literal Adams maps before localization. -/
theorem original_rf_zero_evaluation_adams :
    zeroRigidBarDiagramAdams A₀ a₀ ≫ zeroRigidBarEvaluation R X hR =
      zeroRigidBarEvaluation R X hR ≫ Functor.whiskerRight (f₀).hom (U ⋙ SR) := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨I, x⟩
  have he := NatTrans.congr_app (rigidEvalNat_post a I) (zeroRS Y.n)
  change (rigPost a I (zeroRS Y.n)).functor.singNerveMap ≫ rigidEvalAug R X I (zeroRS Y.n) =
    rigidEvalAug R X I (zeroRS Y.n) ≫ (SR).map ((a₀.val).φ Y.n I (zeroRS Y.n)) at he
  have h :
      (rigPost a I (zeroRS Y.n)).functor.singNerveMap ≫ zeroRigidBarEvalPiece R X Y.n I =
        zeroRigidBarEvalPiece R X Y.n I ≫ (SR).map ((U).map ((f₀).hom.app Y)) := by
    unfold zeroRigidBarEvalPiece
    rw [← Category.assoc, he, Category.assoc, ← (SR).map_comp,
      sectionInclusion_post A₀ a₀ Y.n I,
      (SR).map_comp, Category.assoc]
  change (zeroRigidBarEvalPiece R X Y.n I).app K
      ((rigPost a I (zeroRS Y.n)).functor.singNerveMap.app K x) =
    ((SR).map ((U).map ((f₀).hom.app Y))).app K ((zeroRigidBarEvalPiece R X Y.n I).app K x)
  exact RigS.appEq h K x

end StrictAction

local notation "SR" => (SSet.toTop ⋙ TopCat.toSSet)
local notation "U" => PtSSet.toSSet

variable (Bpre : RigSObj.{1}) (adamsMap : Bpre ⟶ Bpre)
local notation "R" => Constr.RF.obj Bpre
local notation "ψ" => Constr.RF.map adamsMap

variable (X : SmashPow.PtSSet.{1})
  (hR : IsSectioned X R) (hψ : RigSObj.IsEquiv ψ)

local notation "A" => (⟨R, hR⟩ : Sectioned X)
local notation "a" => (@StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence X A A ψ hψ)
local notation "B" => zeroRigidBarDiagram R X hR

local notation "f₀" => RigSHom.zeroNat (show RigSHom (R).X (R).X from ψ)

open private singRealSigmaMap isIso_singRealSigmaMap singRealSigmaMap_ι gradeSumSigmaIso
  from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.EvaluationWeakEquivalence

/-- The native RF evaluation is a weak equivalence at every finite pointed set. -/
theorem original_rf_zero_evaluation_level_weak (hRF : IsSectioned X R) (n : ℕ) :
    SSetW.IsWeakEquivalence ((zeroRigidBarEvaluation R X hRF).app (FinPt.of n)) := by
  let J := ULift.{1} (Vec n)
  let Z : J → SSet.{1} := fun j => (R).X.zeroGraded.fiber n j.down
  let e := (gradedSigmaIso (R).X.zeroGraded n).symm
  let gradeIso := gradeSumSigmaIso R X n
  let f (j : J) : (rigidBar R X j.down (zeroRS n)).singNerve ⟶ (SR).obj (Z j) :=
    rigidEvalAug R X j.down (zeroRS n) ≫ (SR).map (zSecIso R n j.down).hom
  let tail := singRealSigmaMap Z e
  have hf (j : J) : SSetW.IsWeakEquivalence (f j) :=
    (rigidEvalAug_weak R X j.down (zeroRS n)
      (StableAdams.RigidSubsetReedyRealization.realizedRigidHyp R X hRF n j.down
        (StableAdams.RigidSubsetReedyRealization.RF_realized_reedy_serre Bpre n j.down))).comp
      (SSetW.isWeakEquivalence_of_isIso _)
  have htail (j : J) :
      sigmaSSetι (fun i : J => (SR).obj (Z i)) j ≫ tail =
        (SR).map (fv (R).X.zeroGraded n j.down) := by
    rw [show tail = singRealSigmaMap Z e from rfl, singRealSigmaMap_ι]
    rfl
  have factor :
      (zeroRigidBarEvaluation R X hRF).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) =
        gradeIso.hom ≫ sigmaSSetMap f ≫ tail := by
    refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨I, x⟩
    have hι := htail (ULift.up I)
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hι K) ((f ⟨I⟩).app K x)
    rw [zeroRigidBarEvaluation_app_grade]
    change (zeroRigidBarEvalPiece R X n I).app K x = tail.app K ⟨⟨I⟩, (f ⟨I⟩).app K x⟩
    change tail.app K ⟨⟨I⟩, (f ⟨I⟩).app K x⟩ =
      ((SR).map (fv (R).X.zeroGraded n I)).app K ((f ⟨I⟩).app K x) at he
    rw [he]
    change ((rigidEvalAug R X I (zeroRS n) ≫
      (SR).map ((zSecIso R n I).hom ≫ fv (R).X.zeroGraded n I)).app K) x = _
    rw [(SR).map_comp, ← Category.assoc]
    rfl
  have : IsIso tail := isIso_singRealSigmaMap Z e
  rw [factor]
  exact (SSetW.isWeakEquivalence_of_isIso gradeIso.hom).comp
    ((isWeakEquivalence_sigmaSSetMap f hf).comp (SSetW.isWeakEquivalence_of_isIso tail))

open private gradePointedDiagram from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum
open private liftEvaluation from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation

private def rfZeroRigidBarBaseVertex (hRF : IsSectioned X R) :
    ((zeroRigidBarDiagram R X hRF).obj (FinPt.of 0)).obj (op ⦋0⦌) := by
  have hS : zeroRS 0 = fullRS 0 := RigidSubset.ext RigS.zero_full_eq
  let b : (((R).X.sec 0 vec00).obj (zeroRS 0)).obj (op ⦋0⦌) :=
    (eqToHom (congrArg ((R).X.sec 0 vec00).obj hS.symm)).app _
      (StableAdams.ArithmeticFractureSquare.RigidReedyU.PtDiag.Unit.pt0 R)
  let H := StableAdams.RigidSubsetReedyRealization.realizedRigidHyp R X hRF 0 vec00
    (StableAdams.RigidSubsetReedyRealization.RF_realized_reedy_serre Bpre 0 vec00)
  let c := Classical.choice
    ((rigid_fiber_orbit_weak_equivalences H (RealizationPiZero.vertex b)).1)
  let x : RigidObCoord (selfEqFixedSmash X) (mayGrade vec00) (zeroRS 0) :=
    (ptVS (selfEqFixedSmash X) (mayGrade vec00) (zeroRS 0), 1)
  exact ⟨vec00, (rigidBar R X vec00 (zeroRS 0)).singBase (x, c.val) (op ⦋0⦌)⟩

/-- The corrected zero-bar Γ-space of the literal RF source uses only the RF Sectioned proof. -/
def rfZeroRigidBarGamma (hRF : IsSectioned X R) : GammaSpace.{1} :=
  ⟨gradePointedDiagram (zeroRigidBarDiagram R X hRF) (rfZeroRigidBarBaseVertex Bpre X hRF),
    zeroRigidBarGradeSum_zero_subsingleton Bpre X⟩

local notation "G" => rfZeroRigidBarGamma Bpre X hR
local notation "Z" => (R).X.zeroGamma

def rfZeroRigidBarGammaAdams (hRF : IsSectioned X R) (hA : RigSObj.IsEquiv ψ) :
    rfZeroRigidBarGamma Bpre X hRF ⟶ rfZeroRigidBarGamma Bpre X hRF := by
  let S : Sectioned X := ⟨R, hRF⟩
  let f : S ⟶ S := StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence ψ hA
  let F := rfZeroRigidBarGamma Bpre X hRF
  let op : F.obj ⋙ PtSSet.toSSet ⟶ F.obj ⋙ PtSSet.toSSet := zeroRigidBarDiagramAdams S f
  exact ObjectProperty.homMk (liftEvaluation op F.property)

def rfSingularZeroGammaAdams : SgB Z ⟶ SgB Z :=
  ObjectProperty.homMk (Functor.whiskerRight (f₀).hom sgF)

def rfZeroRigidBarGammaEval (hRF : IsSectioned X R) : rfZeroRigidBarGamma Bpre X hRF ⟶ SgB Z := by
  let F := rfZeroRigidBarGamma Bpre X hRF
  let T := SgB Z
  let ev : F.obj ⋙ PtSSet.toSSet ⟶ T.obj ⋙ PtSSet.toSSet := zeroRigidBarEvaluation R X hRF
  exact ObjectProperty.homMk (liftEvaluation ev T.property)

theorem original_rf_zero_gamma_eval_level_weak (hRF : IsSectioned X R) :
    GammaSpace.IsLevelWeakEquivalence (rfZeroRigidBarGammaEval Bpre X hRF).hom := by
  rintro ⟨n⟩
  change SSetW.IsWeakEquivalence ((U).map (liftHom _ _))
  rw [toSSet_map_liftHom]
  exact original_rf_zero_evaluation_level_weak Bpre X hRF n

theorem original_rf_zero_gamma_eval_adams (hRF : IsSectioned X R) (hAdams : RigSObj.IsEquiv ψ) :
    rfZeroRigidBarGammaAdams Bpre adamsMap X hRF hAdams ≫
        rfZeroRigidBarGammaEval Bpre X hRF =
      rfZeroRigidBarGammaEval Bpre X hRF ≫
        rfSingularZeroGammaAdams Bpre adamsMap := by
  let source : Sectioned X := ⟨R, hRF⟩
  let shift : source ⟶ source := StableAdams.SectionedFibrationInvariance.sectionedHomOfEquivalence ψ hAdams
  have hs := original_rf_zero_evaluation_adams source shift
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y ↦ ext_of_toSSet ?_)
  change (U).map (liftHom _ _ ≫ liftHom _ _) = (U).map (liftHom _ _ ≫ sgF.map ((f₀).hom.app Y))
  simp only [Functor.map_comp, toSSet_map_liftHom]
  exact NatTrans.congr_app hs Y

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

private abbrev pair {V : GammaSpace.{1}} (f : V ⟶ V) :=
  parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1}) (𝟙 V.nabla) (GammaSpace.nablaMap f)

private def evalOrbitsIso {V W : GammaSpace.{1}} (f : V ⟶ V) (g : W ⟶ W)
    (e : V ⟶ W) (hsq : f ≫ e = e ≫ g) (he : GammaSpace.IsLevelWeakEquivalence e.hom) :
    RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q.obj (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj (pair f)) ≅
      RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q.obj (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj (pair g)) := by
  let m := GammaSpace.nablaMap e
  have h : GammaSpace.nablaMap f ≫ m = m ≫ GammaSpace.nablaMap g := by
    change nablaFunctor.map f ≫ nablaFunctor.map e = nablaFunctor.map e ≫ nablaFunctor.map g
    rw [← Functor.map_comp, ← Functor.map_comp, hsq]
  let δ : pair f ⟶ pair g := parallelPairHom _ _ _ _ m m (by simp) h
  have hm := RelativeCategoryHammocks.levelWeak_le_stableWeak (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence e he)
  have hδ : ∀ k, Spectrum.IsStableWeakEquivalence (δ.app k) := by
    rintro (_ | _) <;> exact hm
  exact Localization.isoOfHom RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q
    RelativeCategoryHammocks.stableWeakEquivalences (StableAdams.SequentialDerivedCoequalizer.derivedFunctor.map δ)
    (StableAdams.SequentialDerivedCoequalizer.derivedFunctor_weak δ hδ)

local notation "g" => rfSingularZeroGammaAdams Bpre adamsMap
local notation "Q" => RelativeCategoryHammocks.stableWeakEquivalences.{1}.Q
local notation "D" => StableAdams.SequentialDerivedCoequalizer.derivedFunctor

/-- The literal RF Adams orbits compare with the corrected-bar orbits in the stable localization. -/
def original_rf_to_bar_derived_orbits (hRF : IsSectioned X R) (hAdams : RigSObj.IsEquiv ψ) :
    (Q).obj ((D).obj (pair f₀)) ≅
      (Q).obj ((D).obj (pair (rfZeroRigidBarGammaAdams Bpre adamsMap X hRF hAdams))) := by
  let barAction := rfZeroRigidBarGammaAdams Bpre adamsMap X hRF hAdams
  have hu : f₀ ≫ uB Z = uB Z ≫ g := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun Y ↦ uF.naturality ((f₀).hom.app Y))
  let eRF := evalOrbitsIso f₀ g (uB Z) hu (uB_weak Z)
  let eBar := evalOrbitsIso barAction g (rfZeroRigidBarGammaEval Bpre X hRF)
    (original_rf_zero_gamma_eval_adams Bpre adamsMap X hRF hAdams)
    (original_rf_zero_gamma_eval_level_weak Bpre X hRF)
  exact eRF ≪≫ eBar.symm

end StableAdams.SectionedFibrationClassification.CBar
