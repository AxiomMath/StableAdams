module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.Iso
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.StabilizationHom
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.SingularNerveStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})
private abbrev C := selfEqDiscreteFixedSmash X
private abbrev T := tensorRightK (C X).toKPermCat ((C X).obEquiv.symm ⟨1, PUnit.unit⟩)

/-- The functor on one-object bars induced by the continuous smash stabilization homomorphism. -/
def selfEqRankMonoidBarTensor (k : ℕ) :
    KArrowFunctor (selfEqRankMonoidAction X k).actionCat (selfEqRankMonoidAction X (k+1)).actionCat where
  obMap x := x
  morMap f := (f.1, selfEqTensorOneHom X k f.2)
  continuous_obMap := continuous_id
  continuous_morMap := by
    letI := (selfEqRankMonoidAction X k).actionCat.cgMor
    exact continuous_toKSpace_of_cg ((continuous_fst.comp continuous_kspace_val).prodMk
      ((selfEqTensorOneHom X k).continuous.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident x := congrArg (fun f : SM X (k+1) => (x, f)) (map_one (selfEqTensorOneHom X k))
  morMap_comp f g _ := congrArg (fun u : SM X (k+1) => (f.1, u)) (map_mul (selfEqTensorOneHom X k) f.2 g.2)

private theorem tensor_inclusion (k : ℕ) :
    (selfEqRankMonoidBarTensor X k).comp (selfEqRankMonoidInclusion X (k+1)) =
      (selfEqRankMonoidInclusion X k).comp (T X) := by
  apply kfunctor_ext
  · funext x; cases x; rfl
  · funext f
    rcases f with ⟨x, g⟩
    cases x
    exact (selfEqTensorOneHom_arrow X k g).symm

private theorem tensor_grade (k : ℕ) :
    (selfEqRankMonoidBarTensor X k).singNerveMap ≫ (selfEqRankMonoidGradeIso X (k+1)).hom =
      (selfEqRankMonoidGradeIso X k).hom ≫ selfEqUnaryTensorMap X k := by
  apply (cancel_mono (selfEqUnaryGrade X (k+1)).ι).mp
  change (selfEqRankMonoidBarTensor X k).singNerveMap ≫ (selfEqRankMonoidInclusion X (k+1)).singNerveMap =
    (selfEqRankMonoidInclusion X k).singNerveMap ≫ (T X).singNerveMap
  exact ((KArrowFunctor.singNerveMap_comp _ _).symm.trans
    (congrArg KArrowFunctor.singNerveMap (tensor_inclusion X k))).trans
    (KArrowFunctor.singNerveMap_comp _ _)

/-- The componentwise comparison between the bar sequence and the literal May grade sequence. -/
def mayZeroSectionGammaRankMonoidBarIso (k : ℕ) :
    (selfEqRankMonoidAction X k).actionCat.singNerve ≅ mayZeroSectionGammaGradeFamily X (unaryNatGrade k) :=
  selfEqRankMonoidGradeIso X k ≪≫ (mayZeroSectionGammaGradeUnaryIso X k).symm

theorem mayZeroSectionGammaRankMonoidBarIso_natural (k : ℕ) :
    (selfEqRankMonoidBarTensor X k).singNerveMap ≫ (mayZeroSectionGammaRankMonoidBarIso X (k+1)).hom =
      (mayZeroSectionGammaRankMonoidBarIso X k).hom ≫ mayZeroSectionGammaGradeTensorMap X k := by
  apply (cancel_mono (mayZeroSectionGammaGradeUnaryIso X (k+1)).hom).mp
  simp only [mayZeroSectionGammaRankMonoidBarIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, mayZeroSectionGammaGradeUnaryIso_tensor, Iso.inv_hom_id_assoc]
  exact tensor_grade X k

end StableAdams.EvenPicardSpectrum
