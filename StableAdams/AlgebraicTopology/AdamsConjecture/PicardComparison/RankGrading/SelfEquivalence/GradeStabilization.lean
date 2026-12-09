module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.NatGrade
public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.TensorByObject
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeDecomposition
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.McDuffSegalGroupCompletion

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})

private abbrev D := selfEqDiscreteFixedSmash X
private abbrev P := (D X).toKPermCat
private abbrev unitOb := (D X).obEquiv.symm ⟨1, PUnit.unit⟩
private abbrev shiftOne := ((epsOne (P X)).comp (tensorRightK (P X) (unitOb X))).comp (sigOne (P X))

private theorem rank_shiftOne (a : (mayCatAt (D X) 1).Ob) :
    rank (D X) 1 ((shiftOne X).obMap a) = fun t => rank (D X) 1 a t + 1 := by
  funext t
  have ht : t = oneS := by
    rcases t with ⟨j, hj⟩
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  subst t
  let y := (P X).tensorOb ((epsOne (P X)).obMap a) (unitOb X)
  change (D X).grade ((epsOne (P X)).obMap ((sigOne (P X)).obMap y)) = _
  rw [show (epsOne (P X)).obMap ((sigOne (P X)).obMap y) = y from
    congrArg (fun f => f.obMap y) (epsOne_sigOne (P := P X))]
  exact (congrArg Sigma.fst ((D X).tensorOb_eq _ _)).trans (by simp [unitOb]; rfl)

private theorem rank_shiftSimplex {K : SimplexCategoryᵒᵖ} (s : (mayCatAt (D X) 1).singNerve.obj K) :
    simplexRank (D X) ((shiftOne X).singNerveMap.app K s) =
      fun t => simplexRank (D X) s t + 1 :=
  gRank_singNerveMap (C := mayCatAt (D X) 1) (continuous_rank (P := D X)) (rank_arr (D X) 1)
    (shiftOne X) (rank (D X) 1) (fun r t => r t + 1) (rank_shiftOne X) s

private def restrictUnary (G : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.GradedGamma.{1})
    (i j : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1) (f : G.E.level 1 ⟶ G.E.level 1)
    (h : ∀ K (s : (G.fiber 1 i).obj K), G.grade 1 K (f.app K s.val) = j) :
    G.fiber 1 i ⟶ G.fiber 1 j where
  app K := TypeCat.ofHom fun s => ⟨f.app K s.val, h K s⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext (ConcreteCategory.congr_hom (f.naturality θ) s.val)

/-- Tensor a unary simplex by the rank-one object in its actual grade fibre. -/
def mayZeroSectionGammaGradeTensorMap (k : ℕ) :
    mayZeroSectionGammaGradeFamily X (unaryNatGrade k) ⟶
      mayZeroSectionGammaGradeFamily X (unaryNatGrade (k + 1)) :=
  restrictUnary (BGX X).G _ _ (shiftOne X).singNerveMap fun K s => by
    apply (show Function.Injective (fun i : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1 => i.val 1) from
      fun i j h => congrArg ULift.down (unaryNatGrade.symm.injective
        (show unaryNatGrade.symm ⟨i⟩ = unaryNatGrade.symm ⟨j⟩ from h)))
    change (objGrade (simplexRank (D X) ((shiftOne X).singNerveMap.app K s.val))).val 1 = k + 1
    rw [show ∀ r, (objGrade r).val 1 = r oneS from fun r => extGrade_coe r oneS]
    refine (congrFun (rank_shiftSimplex X s.val) oneS).trans ?_
    have h := congrArg (fun i : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec 1 => i.val 1) s.property
    exact congrArg (· + 1) ((extGrade_coe (simplexRank (D X) s.val) oneS).symm.trans h)

private abbrev labelChart := PtSSet.toSSet.mapIso
  ((IsReduced.ι ⋙ (evaluation _ _).obj (FinPt.of 1)).mapIso (mayZeroSectionLabelIso X))

private def rawInclusion (k : ℕ) : mayZeroSectionGammaGradeFamily X (unaryNatGrade k) ⟶
    (mayCatAt (D X) 1).singNerve where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

private theorem grade_chart (k : ℕ) :
    mayZeroSectionGammaGradeInclusion X (unaryNatGrade k) ≫ (mayZeroSectionGammaUnaryIso X).hom =
      rawInclusion X k ≫ (oneSingIso (P X)).hom := by
  have h : mayZeroSectionGammaGradeInclusion X (unaryNatGrade k) =
      rawInclusion X k ≫ (labelChart X).inv := rfl
  rw [h]
  change (_ ≫ (labelChart X).inv) ≫ (labelChart X).hom ≫ _ = _
  exact (Category.assoc (rawInclusion X k) (labelChart X).inv _).trans
    (congrArg ((rawInclusion X k) ≫ ·) ((labelChart X).inv_hom_id_assoc _))

private theorem shift_chart (k : ℕ) :
    mayZeroSectionGammaGradeTensorMap X k ≫ rawInclusion X (k+1) ≫ (oneSingIso (P X)).hom =
      rawInclusion X k ≫ (oneSingIso (P X)).hom ≫ (tensorRightK (P X) (unitOb X)).singNerveMap := by
  have h : mayZeroSectionGammaGradeTensorMap X k ≫ rawInclusion X (k+1) =
      rawInclusion X k ≫ (shiftOne X).singNerveMap := by
    ext K s
    rfl
  rw [← Category.assoc, h]
  simp only [shiftOne, KArrowFunctor.singNerveMap_comp, Category.assoc]
  change _ ≫ _ ≫ _ ≫ (oneSingIso (P X)).inv ≫ (oneSingIso (P X)).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The fold action on homology carries each summand by the restricted tensor map. -/
theorem mayZeroSectionGammaGradeTensor_homology_square (k q : ℕ) :
    SSet.homologyMap (mayZeroSectionGammaGradeInclusion X (unaryNatGrade k)) liftedIntegerCoefficient q ≫
      actH (ULift.{1} ℤ) (mayZeroSectionGamma X) (mayZeroSectionGamma_isSpecial X) (mayZeroSectionGammaRankOneVertex X) q =
    SSet.homologyMap (mayZeroSectionGammaGradeTensorMap X k) liftedIntegerCoefficient q ≫
      SSet.homologyMap (mayZeroSectionGammaGradeInclusion X (unaryNatGrade (k+1))) liftedIntegerCoefficient q := by
  let H : SSet.{1} ⥤ ModuleCat.{1} (ULift.{1} ℤ) := (SSet.chainComplexFunctor (ModuleCat.{1} (ULift.{1} ℤ))).obj liftedIntegerCoefficient ⋙
    HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) q
  apply (cancel_mono (H.mapIso (mayZeroSectionGammaUnaryIso X)).hom).mp
  change (_ ≫ _) ≫ SSet.homologyMap (mayZeroSectionGammaUnaryIso X).hom liftedIntegerCoefficient q =
    (_ ≫ _) ≫ SSet.homologyMap (mayZeroSectionGammaUnaryIso X).hom liftedIntegerCoefficient q
  rw [Category.assoc, mayZeroSectionGamma_actH_rankOne_tensor, ← Category.assoc,
    ← SSet.homologyMap_comp, grade_chart, Category.assoc, ← SSet.homologyMap_comp,
    ← SSet.homologyMap_comp _ _ _ (mayZeroSectionGammaGradeInclusion X (unaryNatGrade (k+1))) (mayZeroSectionGammaUnaryIso X).hom,
    grade_chart, ← SSet.homologyMap_comp]
  exact congrArg (fun f => SSet.homologyMap f liftedIntegerCoefficient q)
    ((Category.assoc _ _ _).trans (shift_chart X k).symm)

end StableAdams.EvenPicardSpectrum
