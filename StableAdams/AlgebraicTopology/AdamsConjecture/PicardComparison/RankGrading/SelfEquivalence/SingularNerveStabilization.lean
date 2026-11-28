module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.SingularNerveGrade
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})
private abbrev D := selfEqDiscreteFixedSmash X
private abbrev P := (D X).toKPermCat
private abbrev C := (P X).toKArrowCat
private abbrev T := tensorRightK (P X) ((D X).obEquiv.symm ⟨1, PUnit.unit⟩)

private theorem tensorRank {K : SimplexCategoryᵒᵖ} (s : (C X).singNerve.obj K) :
    gRank (C := C X) (D X).grade ((T X).singNerveMap.app K s) =
      gRank (C := C X) (D X).grade s + 1 := by
  refine gRank_singNerveMap (C := C X) (ρ := (D X).grade)
    ((continuous_sigma_iff.2 fun _ => continuous_const :
      Continuous (Sigma.fst : (Σ i, (D X).V i) → ℕ)).comp (D X).obEquiv.continuous)
    (grade_src_eq_tgt (D X)) (T X) (D X).grade (· + 1) (fun a => ?_) s
  exact (congrArg Sigma.fst ((D X).tensorOb_eq a _)).trans (by simp; rfl)

/-- Tensor by the identity on one more factor in the singular self-equivalence nerve. -/
def selfEqUnaryTensorMap (k : ℕ) :
    (selfEqUnaryGrade X k).toSSet ⟶ (selfEqUnaryGrade X (k+1)).toSSet where
  app K := TypeCat.ofHom fun s => ⟨(T X).singNerveMap.app K s.val,
    (tensorRank X s.val).trans (congrArg (· + 1) s.property)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext (ConcreteCategory.congr_hom ((T X).singNerveMap.naturality f) s.val)

/-- Evaluation at the singleton strictly intertwines the two grade transitions. -/
theorem mayZeroSectionGammaGradeUnaryIso_tensor (k : ℕ) :
    mayZeroSectionGammaGradeTensorMap X k ≫ (mayZeroSectionGammaGradeUnaryIso X (k+1)).hom =
      (mayZeroSectionGammaGradeUnaryIso X k).hom ≫ selfEqUnaryTensorMap X k := by
  let e := oneSingIso (P X)
  let f := ((epsOne (P X)).comp (T X)).comp (sigOne (P X))
  have h : f.singNerveMap ≫ e.hom = e.hom ≫ (T X).singNerveMap := by
    simp only [f, KArrowFunctor.singNerveMap_comp, Category.assoc]
    change _ ≫ _ ≫ e.inv ≫ e.hom = _
    rw [e.inv_hom_id, Category.comp_id]
    rfl
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro s
  let x : (mayCatAt (D X) 1).singNerve.obj K := s.val
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h K) x
  exact Subtype.ext hx

end StableAdams.EvenPicardSpectrum
