module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.IntegralRank
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.RationalEquivalence.Equivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.EvenPicardSpectrum StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.Bar StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option quotPrecheck false

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "j" => rfZeroRigidBarMayClassifier Bpre X hR
local notation "hj" => original_rf_may_classifier_adams Bpre a X hR hA
local notation "r₁" => RankOneFractureZero.rankOne
local notation "src" => originalRFZeroGradedGamma Bpre X hR
local notation "tgt" => (mayRigSObjK (selfEqFixedSmash X)).X.zeroGraded
local notation "R" => GradedGamma.fiber src 1 r₁

private abbrev unary : GammaSpace.{1} ⥤ SSet.{1} := evalU (FinPt.of 1)

private def fibreInclusion (G : GradedGamma.{1}) (r : Vec 1) :
    G.fiber 1 r ⟶ unary.obj G.E where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

private def gradedAdams : GradedHom src src where
  f := m
  grade_f := fun _ _ _ => rfl

private abbrev fibreAdams := (gradedAdams p q hpq).fiberMap 1 r₁
private abbrev fibreJ := (rfZeroRigidBarMayClassifier_graded Bpre X hR).fiberMap 1 r₁

private theorem fibreJ_invariant : fibreAdams p q hpq ≫ fibreJ p q hpq = fibreJ p q hpq := by
  rw [← GradedHom.fiberMap_comp]
  exact congrArg (fun u : GradedHom src tgt => u.fiberMap 1 r₁) (GradedHom.ext hj)

private def project (K T : SSet.{1}) : prodSSet K T ⟶ K where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

private def endpoints {K : SSet.{1}} (u : K ⟶ K) : prodSSet K twoPoints ⟶ K where
  app k := TypeCat.ofHom fun x => if x.2.down then u.app k x.1 else x.1
  naturality k l θ := by
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with ⟨x, ⟨b⟩⟩
    cases b
    · rfl
    · exact NatTrans.naturality_apply u θ x

/-- The literal simplicial interval pushout of the corrected unary rank-one Adams operation. -/
abbrev placCorrectedRankOneUnaryInterval : SSet.{1} :=
  pushout (prodMap (𝟙 R) ends) (endpoints (fibreAdams p q hpq))

private theorem mayCocone :
    prodMap (𝟙 R) ends ≫ project R interval ≫ fibreJ p q hpq =
      endpoints (fibreAdams p q hpq) ≫ fibreJ p q hpq := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  rcases x with ⟨x, ⟨b⟩⟩
  cases b
  · rfl
  · exact congrArg (fun g : R ⟶ GradedGamma.fiber tgt 1 r₁ => g.app k x) (fibreJ_invariant p q hpq).symm

/-- The strict corrected rank-one classifier into the unary May grade-one sphere model. -/
def placCorrectedRankOneUnaryToMayGrade : placCorrectedRankOneUnaryInterval p q hpq ⟶ GradedGamma.fiber tgt 1 r₁ :=
  pushout.desc (project R interval ≫ fibreJ p q hpq) (fibreJ p q hpq) (mayCocone p q hpq)

private def intervalToTensor (K : SSet.{1}) : prodSSet R K ⟶ unary.obj (tensObj Z K) where
  app _ := TypeCat.ofHom fun x => PointedSmash.mk x.1.val (some x.2)
  naturality _ _ _ := rfl

private theorem unaryCocone :
    prodMap (𝟙 R) ends ≫ intervalToTensor p q hpq interval ≫ unary.map (gammaHomotopy (𝟙 Z) m) =
      endpoints (fibreAdams p q hpq) ≫ fibreInclusion src r₁ ≫ unary.map (gammaBase (𝟙 Z) m) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  have h := congrArg (fun g : tensObj Z twoPoints ⟶ gammaCylinder (𝟙 Z) m =>
    ((g.hom.app (FinPt.of 1)).app k).toFun (PointedSmash.mk x.1.val (some x.2)))
    (pushout.condition (f := tensMapR Z ends) (g := endptGamma (𝟙 Z) m))
  rcases x with ⟨x, ⟨b⟩⟩
  cases b <;> exact h

/-- Inclusion of the full corrected rank-one unary pushout into the evaluated Γ pushout. -/
def placCorrectedRankOneUnaryIntervalInclusion :
    placCorrectedRankOneUnaryInterval p q hpq ⟶ unary.obj (gammaCylinder (𝟙 Z) m) :=
  pushout.desc (intervalToTensor p q hpq interval ≫ unary.map (gammaHomotopy (𝟙 Z) m))
    (fibreInclusion src r₁ ≫ unary.map (gammaBase (𝟙 Z) m)) (unaryCocone p q hpq)

/-- On the entire rank-one pushout the actual left map is the restriction of the strict Γ extension. -/
theorem placCorrectedRankOneUnaryToMayGrade_inclusion :
    placCorrectedRankOneUnaryToMayGrade p q hpq ≫ fibreInclusion tgt r₁ =
      placCorrectedRankOneUnaryIntervalInclusion p q hpq ≫ unary.map (gammaInvariantExtension m j hj) := by
  apply pushout.hom_ext
  · simp only [placCorrectedRankOneUnaryToMayGrade, placCorrectedRankOneUnaryIntervalInclusion,
      pushout.inl_desc_assoc, Category.assoc, ← Functor.map_comp, gammaInvariantExtension_interval]
    rfl
  · simp only [placCorrectedRankOneUnaryToMayGrade, placCorrectedRankOneUnaryIntervalInclusion,
      pushout.inr_desc_assoc, Category.assoc, ← Functor.map_comp]
    exact congrArg (fun u => fibreInclusion src r₁ ≫ unary.map u)
      (gammaInvariantExtension_base m j hj).symm

private abbrev mayLabelHom := (RigSHom.zeroNatGraded (rigHomK (selfEqProj X))).comp
  (mayRigSK (selfEqDiscreteFixedSmash X)).zeroInclGraded

private abbrev mayLabelInv := (mayRigSK (selfEqDiscreteFixedSmash X)).zeroProjGraded.comp
  (RigSHom.zeroNatGraded (rigHomK (selfEqSec X)))

/-- The literal rank-one May zero section identifies with its grade in the label model. -/
def placMayRankOneZeroGradeIso :
    GradedGamma.fiber (mayRigSObjK (selfEqFixedSmash (singularLocalTwoSphere p))).X.zeroGraded 1 r₁ ≅
      mayZeroSectionGammaGradeFamily (singularLocalTwoSphere p) (unaryNatGrade 1) where
  hom := (mayLabelHom p).fiberMap 1 r₁
  inv := (mayLabelInv p).fiberMap 1 r₁
  hom_inv_id := by
    rw [← GradedHom.fiberMap_comp, ← GradedHom.fiberMap_id]
    exact congrArg (fun f => GradedHom.fiberMap f 1 r₁)
      (GradedHom.ext (mayZeroSectionLabelIso X).hom_inv_id)
  inv_hom_id := by
    rw [← GradedHom.fiberMap_comp, ← GradedHom.fiberMap_id]
    exact congrArg (fun f => GradedHom.fiberMap f 1 r₁)
      (GradedHom.ext (mayZeroSectionLabelIso X).inv_hom_id)

theorem placMayRankOneZeroGradeIso_inclusion :
    (placMayRankOneZeroGradeIso p).hom ≫ mayZeroSectionGammaGradeInclusion X (unaryNatGrade 1) =
      fibreInclusion tgt r₁ := by
  let u := unary.mapIso (mayZeroSectionLabelIso X)
  change (placMayRankOneZeroGradeIso p).hom ≫ fibreInclusion (BGX X).G r₁ ≫ u.inv =
    fibreInclusion tgt r₁
  rw [← Category.assoc]
  change (fibreInclusion tgt r₁ ≫ u.hom) ≫ u.inv = _
  have h : fibreInclusion tgt r₁ ≫ 𝟙 (unary.obj (mayZeroSectionGamma X)) = fibreInclusion tgt r₁ :=
    Category.comp_id _
  exact (Category.assoc _ _ _).trans ((congrArg (fibreInclusion tgt r₁ ≫ ·) u.hom_inv_id).trans h)

/-- The strict left arrow into the one-object bar of rank-one sphere self-equivalences. -/
def placCorrectedRankOneUnaryToSphereBar :
    placCorrectedRankOneUnaryInterval p q hpq ⟶ (selfEqRankMonoidAction X 1).actionCat.singNerve :=
  placCorrectedRankOneUnaryToMayGrade p q hpq ≫
    (placMayRankOneZeroGradeIso p).hom ≫ (mayZeroSectionGammaRankMonoidBarIso X 1).inv

/-- The direct sphere-bar classifier agrees with the literal Γ cocone on the full pushout. -/
theorem placCorrectedRankOneUnaryToSphereBar_inclusion :
    placCorrectedRankOneUnaryToSphereBar p q hpq ≫
        (mayZeroSectionGammaRankMonoidBarIso X 1).hom ≫ mayZeroSectionGammaGradeInclusion X (unaryNatGrade 1) =
      placCorrectedRankOneUnaryIntervalInclusion p q hpq ≫ unary.map (gammaInvariantExtension m j hj) := by
  simp only [placCorrectedRankOneUnaryToSphereBar, Category.assoc, Iso.inv_hom_id_assoc,
    placMayRankOneZeroGradeIso_inclusion]
  exact placCorrectedRankOneUnaryToMayGrade_inclusion p q hpq

end StableAdams.PLocalStableAdamsConjecture
