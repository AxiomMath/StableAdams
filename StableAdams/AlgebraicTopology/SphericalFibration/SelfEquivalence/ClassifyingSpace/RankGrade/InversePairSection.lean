module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.InversePairFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.InversePairToMonoidBar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (k : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev D := selfEqDiscreteFixedSmash (X p)
private abbrev P := (D p).toKPermCat
private abbrev B := (selfEqRankMonoidAction (X p) k).actionCat.singNerve
private abbrev F := (selfEqRankMonoidInversePairFunctor (X p) k).singNerveMap
private abbrev E := mayZeroSectionGammaRankMonoidBarIso (X p) k

private theorem chart_val (Y : SmashPow.PtSSet.{1}) (j : ℕ) (K : SimplexCategoryᵒᵖ)
    (s : (selfEqRankMonoidAction Y j).actionCat.singNerve.obj K) :
    ((sigOne (selfEqDiscreteFixedSmash Y).toKPermCat).singNerveMap.app K
      ((selfEqRankMonoidInclusion Y j).singNerveMap.app K s)) =
    ((mayZeroSectionGammaRankMonoidBarIso Y j).hom.app K s).val := rfl

private theorem eval_square {A B C D : SSet.{1}} (f : A ⟶ B) (g : B ⟶ D) (v : A ⟶ C) (w : C ⟶ D)
    (e : f ≫ g = v ≫ w) (K : SimplexCategoryᵒᵖ) (s : A.obj K) :
    g.app K (f.app K s) = w.app K (v.app K s) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e K) s

private theorem forget_val (Y : SmashPow.PtSSet.{1}) (j : ℕ) (K : SimplexCategoryᵒᵖ)
    (s : (selfEqRankMonoidAction Y j).actionCat.singNerve.obj K) :
    (WMay (selfEqDiscreteFixedSmash Y).toKPermCat (Fin 2) 0).singNerveMap.app K
      ((selfEqRankMonoidInversePairFunctor Y j).singNerveMap.app K s) =
    ((mayZeroSectionGammaRankMonoidBarIso Y j).hom.app K s).val :=
  (eval_square _ _ _ _ (selfEqRankMonoidInversePairFunctor_sing Y j) K s).trans
    (chart_val Y j K s)

def selfEqRankMonoidInversePairGrade : B p k ⟶ inversePairMayGrade p k where
  app K := TypeCat.ofHom fun s => ⟨(F p k).app K s, by
    have h := ((E p k).hom.app K s).property
    exact congrArg (fun v : Vec 1 => v.val 1)
      (((gradedW (D p)).grade_f 1 K ((F p k).app K s)).symm.trans
        ((congrArg ((BGX (X p)).G.grade 1 K) (forget_val (X p) k K s)).trans h))⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (NatTrans.naturality_apply (F p k) g s)

private theorem section_simplex (K : SimplexCategoryᵒᵖ) (s : (B p k).obj K) :
    (inversePairGradeToRankMonoidBar p k).app K ((selfEqRankMonoidInversePairGrade p k).app K s) = s :=
  inversePairGradeToRankMonoidBar_eq_of_forget p k K _ s (forget_val (X p) k K s)

private theorem split_section {A B : SSet.{1}} (f : A ⟶ B) (g : B ⟶ A)
    (h : ∀ K (s : A.obj K), g.app K (f.app K s) = s) : f ≫ g = 𝟙 A :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ (h K))

theorem selfEqRankMonoidInversePairGrade_section :
    selfEqRankMonoidInversePairGrade p k ≫ inversePairGradeToRankMonoidBar p k = 𝟙 (B p k) :=
  split_section _ _ (section_simplex p k)

theorem selfEqRankMonoidInversePairGrade_weak : SSetW.IsWeakEquivalence (selfEqRankMonoidInversePairGrade p k) :=
  SSetW.IsWeakEquivalence.of_comp_left (inversePairGradeToRankMonoidBar_weak p k)
    ((selfEqRankMonoidInversePairGrade_section p k).symm ▸ SSetW.isWeakEquivalence_of_isIso (𝟙 (B p k)))

end StableAdams.EvenPicardSpectrum.MayRectification
