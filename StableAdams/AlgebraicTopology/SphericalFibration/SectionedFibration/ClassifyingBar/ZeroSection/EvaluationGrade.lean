module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
import all StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.ConnectedCover
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.Evaluation

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

open private liftEvaluation from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.PointedEvaluation
open private castGamma from StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpace

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

private abbrev SR : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet
private abbrev constSSet : Type u ⥤ SSet.{u} := CategoryTheory.Functor.const SimplexCategoryᵒᵖ

private abbrev discreteSingIso (I : Type u) :
    TopCat.toSSet.obj (TopCat.discrete.obj I) ≅ constSSet.obj I :=
  TopCat.toSSetIsoConst (TopCat.discrete.obj I)

private theorem discreteSingIso_inv_natural {I J : Type u} (f : I ⟶ J) :
    constSSet.map f ≫ (discreteSingIso J).inv =
      (discreteSingIso I).inv ≫ TopCat.toSSet.map (TopCat.discrete.map f) := by
  refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => ?_)
  apply ((TopCat.discrete.obj J).toSSetObjEquiv K).injective
  exact ContinuousMap.ext fun _ => rfl

private theorem discreteSingIso_hom_natural {I J : Type u} (f : I ⟶ J) :
    (discreteSingIso I).hom ≫ constSSet.map f =
      TopCat.toSSet.map (TopCat.discrete.map f) ≫ (discreteSingIso J).hom := by
  apply (cancel_mono (discreteSingIso J).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [discreteSingIso_inv_natural, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private def realizeDiscrete (I : Type u) :
    SSet.toTop.obj (constSSet.obj I) ⟶ TopCat.discrete.obj I :=
  (sSetTopAdj.homEquiv _ _).symm (discreteSingIso I).inv

private theorem realizeDiscrete_natural {I J : Type u} (f : I ⟶ J) :
    SSet.toTop.map (constSSet.map f) ≫ realizeDiscrete J =
      realizeDiscrete I ≫ TopCat.discrete.map f := by
  apply (sSetTopAdj.homEquiv (constSSet.obj I) (TopCat.discrete.obj J)).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simpa only [realizeDiscrete, Equiv.apply_symm_apply] using discreteSingIso_inv_natural f

private def recoverDiscrete (I : Type u) : SR.obj (constSSet.obj I) ⟶ constSSet.obj I :=
  TopCat.toSSet.map (realizeDiscrete I) ≫ (discreteSingIso I).hom

private theorem recoverDiscrete_unit (I : Type u) :
    sSetTopAdj.unit.app (constSSet.obj I) ≫ recoverDiscrete I = 𝟙 _ := by
  have hm := (sSetTopAdj.homEquiv _ _).apply_symm_apply (discreteSingIso I).inv
  change (sSetTopAdj.homEquiv _ _) (realizeDiscrete I) = (discreteSingIso I).inv at hm
  rw [Adjunction.homEquiv_unit] at hm
  rw [recoverDiscrete, ← Category.assoc, hm, Iso.inv_hom_id]

private theorem recoverDiscrete_natural {I J : Type u} (f : I ⟶ J) :
    SR.map (constSSet.map f) ≫ recoverDiscrete J = recoverDiscrete I ≫ constSSet.map f := by
  change TopCat.toSSet.map (SSet.toTop.map (constSSet.map f)) ≫
    TopCat.toSSet.map (realizeDiscrete J) ≫ (discreteSingIso J).hom =
      (TopCat.toSSet.map (realizeDiscrete I) ≫ (discreteSingIso I).hom) ≫ constSSet.map f
  rw [← Category.assoc, ← TopCat.toSSet.map_comp, realizeDiscrete_natural,
    TopCat.toSSet.map_comp, Category.assoc, Category.assoc, discreteSingIso_hom_natural]

private def constantGrade {K : SSet.{u}} {I : Type u} (i : I) : K ⟶ constSSet.obj I where
  app _ := TypeCat.ofHom fun _ => i
  naturality _ _ _ := rfl

private theorem recoverDiscrete_constant {K : SSet.{u}} {I : Type u} (i : I)
    (L : SimplexCategoryᵒᵖ) (x : (SR.obj K).obj L) :
    ((SR.map (constantGrade (K := K) i) ≫ recoverDiscrete I).app L) x = i := by
  let f : (PUnit.{u+1} : Type u) ⟶ I := TypeCat.ofHom fun _ => i
  have h : constantGrade (K := K) i = constantGrade PUnit.unit ≫ constSSet.map f := rfl
  have hn := recoverDiscrete_natural f
  rw [h, CategoryTheory.Functor.map_comp SR, Category.assoc, hn]
  rfl

private def natRecoveryUnderlying :
    (StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover.SgB natU.{u}).obj ⋙ PtSSet.toSSet ⟶ natU.{u}.obj ⋙ PtSSet.toSSet where
  app Y := recoverDiscrete (MonoidGamma.Vec (ULift.{u} ℕ) Y)
  naturality Y Z d :=
    recoverDiscrete_natural (TypeCat.ofHom (MonoidGamma.push d))

/-- Recover grades from the singular realization of the discrete grade diagram. -/
def correctedZeroNaturalGradeRecovery : StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover.SgB natU.{u} ⟶ natU.{u} :=
  ObjectProperty.homMk (liftEvaluation natRecoveryUnderlying natU.{u}.property)

theorem correctedZeroNaturalGradeRecovery_unit (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    sSetTopAdj.unit.app (PtSSet.toSSet.obj (natU.{u}.obj.obj Y)) ≫
      PtSSet.toSSet.map ((correctedZeroNaturalGradeRecovery.{u}).hom.app Y) = 𝟙 _ := by
  change sSetTopAdj.unit.app (constSSet.obj (MonoidGamma.Vec (ULift.{u} ℕ) Y)) ≫
    PtSSet.toSSet.map (liftHom (natRecoveryUnderlying.{u}.app Y) _) = 𝟙 _
  rw [toSSet_map_liftHom]
  exact recoverDiscrete_unit _

private def sgGrade (R : RigSObj.{u}) :
    StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover.SgB R.X.zeroGamma ⟶ StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover.SgB natU.{u} :=
  ObjectProperty.homMk
    (CategoryTheory.Functor.whiskerRight (gradeHom R.X.zeroGraded).hom StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover.sgF)

/-- The grade on the exact evaluation target, using the actual replacement's zero section. -/
def zeroRigidBarEvaluationTargetGrade (A : RigSObj.{u}) :
    StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover.SgB (RF.obj A).X.zeroGamma ⟶ natU.{u} :=
  sgGrade (RF.obj A) ≫ correctedZeroNaturalGradeRecovery

private abbrev gradeLevel (R : RigSObj.{u}) (n : ℕ) :
    PtSSet.toSSet.obj (R.X.zeroGamma.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) ⟶
      constSSet.obj (MonoidGamma.Vec (ULift.{u} ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :=
  PtSSet.toSSet.map ((gradeHom R.X.zeroGraded).hom.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))

private theorem zeroCoefficientTargetInclusion_grade (R : RigSObj.{u}) (n : ℕ) (I : Vec n) :
    zeroCoefficientTargetInclusion R n I ≫ gradeLevel R n = constantGrade (upV.{u} I) := by
  refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let y : (R.X.zeroGraded.fiber n I).obj K := (zSecIso R n I).hom.app K x
  change upV.{u} (R.X.zeroGraded.grade n K y.1) = upV.{u} I
  exact congrArg (fun I : Vec n => upV.{u} I) y.2

private theorem zeroRigidBarEvalPiece_grade (R : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (n : ℕ) (I : Vec n) (K : SimplexCategoryᵒᵖ)
    (x : (rigidBar R X I (zeroRS n)).singNerve.obj K) :
    ((SR.map (gradeLevel R n) ≫ recoverDiscrete _).app K)
      ((zeroRigidBarEvalPiece R X n I).app K x) = upV.{u} I := by
  let f := zeroCoefficientTargetInclusion R n I
  let g := gradeLevel R n
  let y := (rigidEvalAug R X I (zeroRS n)).app K x
  have h : SR.map f ≫ SR.map g ≫ recoverDiscrete _ =
      SR.map (constantGrade (upV.{u} I)) ≫ recoverDiscrete _ := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp SR]
    exact congrArg (fun k => SR.map k ≫ recoverDiscrete _) (zeroCoefficientTargetInclusion_grade R n I)
  change ((SR.map f ≫ SR.map g ≫ recoverDiscrete _).app K) y = _
  rw [h]
  exact recoverDiscrete_constant (upV.{u} I) K y

open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneUpstreamIntegralRank

end StableAdams.SectionedFibrationClassification.CBar
