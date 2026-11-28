module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarFiberSimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.CBar

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option quotPrecheck false

open private f fibre from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private originalBase originalAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private fibreAdams gradedAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus

private abbrev gammaZero : GammaSpace.{1} ⥤ SSet.{1} :=
  nablaFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet

private abbrev singularReal := SSet.toTop.{1} ⋙ TopCat.toSSet

private abbrev unaryIso (B : GammaSpace.{1}) := PtSSet.toSSet.map B.nablaZeroIso.inv

private theorem unaryIso_natural {B D : GammaSpace.{1}} (v : B ⟶ D) :
    PtSSet.toSSet.map ((v).hom.app (FinPt.of 1)) ≫ unaryIso D =
      unaryIso B ≫ gammaZero.map v := by
  rw [← Functor.map_comp]
  exact (congrArg PtSSet.toSSet.map (ParametrizedSpectrification.nablaZeroIso_inv_naturality v).symm).trans
    (Functor.map_comp _ _ _)

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "adams" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "R" => RF.obj Bpre
local notation "X" => singularLocalTwoSphere p
local notation "grade" => RankOneFractureZero.rankOne
local notation "Z" => originalBase p q
local notation "S" => SgB Z
local notation "m" => originalAdams p q
local notation "s" => singAdams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "u" => uB Z

private abbrev rawInclusion := fv (R).X.zeroGraded 1 grade
private abbrev originalEntrance := RankOneFractureZero.incl p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

/-- The original rank-one grading fibre, evaluated into the same singular Γ zero level. -/
def placOriginalRankOneSingularFibreEntrance :
    singularReal.obj (fibre p q) ⟶ gammaZero.obj S :=
  singularReal.map (rawInclusion p q) ≫ unaryIso S

theorem placOriginalRankOneSingularFibreEntrance_adams :
    singularReal.map (f p q) ≫ placOriginalRankOneSingularFibreEntrance p q =
      placOriginalRankOneSingularFibreEntrance p q ≫ gammaZero.map s := by
  let F := (RigSHom.zeroNatGraded (show RigSHom (R).X (R).X from RF.map adams))
  have h :
      singularReal.map (f p q) ≫ singularReal.map (rawInclusion p q) =
        singularReal.map (rawInclusion p q) ≫ PtSSet.toSSet.map ((s).hom.app (FinPt.of 1)) := by
    change singularReal.map (f p q) ≫ singularReal.map (rawInclusion p q) =
        singularReal.map (rawInclusion p q) ≫
          singularReal.map (PtSSet.toSSet.map ((m).hom.app (FinPt.of 1)))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg singularReal.map (fiberMap_fv F 1 grade)
  let j := singularReal.map (rawInclusion p q)
  let e := PtSSet.toSSet.map ((s).hom.app (FinPt.of 1))
  let i := unaryIso S
  calc
    _ = (singularReal.map (f p q) ≫ j) ≫ i := (Category.assoc _ _ _).symm
    _ = (j ≫ e) ≫ i := congrArg (· ≫ i) h
    _ = j ≫ (e ≫ i) := Category.assoc _ _ _
    _ = j ≫ (i ≫ gammaZero.map s) := congrArg (j ≫ ·) (unaryIso_natural s)
    _ = _ := (Category.assoc _ _ _).symm

theorem placOriginalRankOneSingularFibreEntrance_unit :
    originalEntrance p q ≫ gammaZero.map u =
      sSetTopAdj.unit.app (fibre p q) ≫ placOriginalRankOneSingularFibreEntrance p q := by
  let ι := rawInclusion p q
  have h :
      ι ≫ PtSSet.toSSet.map ((u).hom.app (FinPt.of 1)) =
        sSetTopAdj.unit.app (fibre p q) ≫ singularReal.map ι :=
    sSetTopAdj.unit.naturality ι
  change (ι ≫ unaryIso Z) ≫ gammaZero.map u =
    sSetTopAdj.unit.app (fibre p q) ≫ singularReal.map ι ≫ unaryIso S
  rw [Category.assoc, ← unaryIso_natural, ← Category.assoc, h, Category.assoc]

variable (hpq : p ≠ q)

local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "C" => rfZeroRigidBarGamma Bpre X hR
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "c" => rfZeroRigidBarGammaAdams Bpre adams X hR (fractureAdamsOperation_isEquiv p q hpq)

/-- The strict rank-one corrected unary entrance into its own Γ zero level. -/
def placCorrectedRankOneUnaryFibreEntrance :=
  fv (originalRFZeroGradedGamma Bpre X hR) 1 grade ≫ unaryIso C

theorem placCorrectedRankOneUnaryFibreEntrance_adams :
    fibreAdams p q hpq ≫ placCorrectedRankOneUnaryFibreEntrance p q hpq =
      placCorrectedRankOneUnaryFibreEntrance p q hpq ≫ gammaZero.map c := by
  let j := fv (originalRFZeroGradedGamma Bpre X hR) 1 grade
  have h : fibreAdams p q hpq ≫ j = j ≫ PtSSet.toSSet.map ((c).hom.app (FinPt.of 1)) :=
    fiberMap_fv (gradedAdams p q hpq) 1 grade
  unfold placCorrectedRankOneUnaryFibreEntrance
  rw [← Category.assoc, h, Category.assoc, unaryIso_natural, Category.assoc]

/-- The corrected evaluation and the original Γ unit use the same strict singular entrance. -/
theorem placCorrectedRankOneUnaryFibreEvaluation_entrance :
    placCorrectedRankOneUnaryFibreEntrance p q hpq ≫ gammaZero.map v =
      placCorrectedRankOneUnaryFibreEvaluation p q hpq ≫
        placOriginalRankOneSingularFibreEntrance p q := by
  let j := fv (originalRFZeroGradedGamma Bpre X hR) 1 grade
  let e := placCorrectedRankOneUnaryFibreEvaluation p q hpq
  let w := (placCorrectedRankOneUnaryFibreIso p q hpq).hom
  have hBranch :
      e ≫ singularReal.map (rawInclusion p q) = w ≫ zeroRigidBarEvalPiece R X 1 grade := by
    change (w ≫ rigidEvalAug R X grade (zeroRS 1) ≫ singularReal.map (zSecIso R 1 grade).hom) ≫
      singularReal.map (rawInclusion p q) =
      w ≫ rigidEvalAug R X grade (zeroRS 1) ≫
        singularReal.map ((zSecIso R 1 grade).hom ≫ rawInclusion p q)
    simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  have hEval :
      j ≫ PtSSet.toSSet.map ((v).hom.app (FinPt.of 1)) =
        w ≫ zeroRigidBarEvalPiece R X 1 grade := by
    change j ≫ PtSSet.toSSet.map (liftHom _ _) = _
    rw [toSSet_map_liftHom]
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨r, x⟩, hr⟩
    change r = grade at hr
    subst r
    change ((zeroRigidBarEvaluation R X hR).app (FinPt.of 1)).app k ⟨grade, x⟩ =
      (zeroRigidBarEvalPiece R X 1 grade).app k x
    rw [zeroRigidBarEvaluation_app_grade]
  change (j ≫ unaryIso C) ≫ gammaZero.map v =
    e ≫ singularReal.map (rawInclusion p q) ≫ unaryIso S
  rw [Category.assoc, ← unaryIso_natural, ← Category.assoc, hEval,
    ← Category.assoc e, hBranch]
  rfl

end StableAdams.PLocalStableAdamsConjecture
