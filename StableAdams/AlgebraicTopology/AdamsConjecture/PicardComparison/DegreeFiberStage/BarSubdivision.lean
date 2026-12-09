module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.InversePairSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.RankComponent
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstTagComma
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (k : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev B := (selfEqRankMonoidAction (X p) k).actionCat.singNerve
private abbrev labels := (rectifiedTotalDiagram (inversePairLabelMay (X p))).obj (CoCart.pt 1)
private abbrev F : B p k ⟶ labels p := (selfEqRankMonoidInversePairFunctor (X p) k).singNerveMap
abbrev selfEqRankBarSubdivision := nerve (simplexCategoryOf (B p k))
private abbrev sub := nerveMap (simplexCategoryMap (F p k))
private abbrev first := firstVertexMap (B p k)

private theorem value_square {A B C D : SSet.{1}} (f : A ⟶ B) (g : B ⟶ D) (v : A ⟶ C) (w : C ⟶ D)
    (e : f ≫ g = v ≫ w) (K : SimplexCategoryᵒᵖ) (s : A.obj K) :
    g.app K (f.app K s) = w.app K (v.app K s) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e K) s

private theorem first_square (K : SimplexCategoryᵒᵖ) (s : (selfEqRankBarSubdivision p k).obj K) :
    (firstVertexMap (labels p)).app K ((sub p k).app K s) = (F p k).app K ((first p k).app K s) :=
  value_square _ _ _ _ (firstVertexMap_natural (F p k)) K s

def selfEqRankBarSubdivisionInclude : selfEqRankBarSubdivision p k ⟶ nativeMaySubdivisionGrade p k where
  app K := TypeCat.ofHom fun s => ⟨(sub p k).app K s, by
    let grade := fun z => ((mayGradedE (selfEqDiscreteFixedSmash (X p))).grade 1 K z).val 1
    exact (nativeMaySubdivisionIntrinsicRank p K ((sub p k).app K s)).trans
      ((congrArg grade (first_square p k K s)).trans
        (((selfEqRankMonoidInversePairGrade p k).app K ((first p k).app K s)).property))⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (NatTrans.naturality_apply (sub p k) g s)

theorem selfEqRankBarSubdivisionInclude_first :
    selfEqRankBarSubdivisionInclude p k ≫ inversePairMayGradeSubdivision p k =
      first p k ≫ selfEqRankMonoidInversePairGrade p k := by
  ext K s
  exact Subtype.ext (first_square p k K s)

theorem selfEqRankBarSubdivisionInclude_weak : SSetW.IsWeakEquivalence (selfEqRankBarSubdivisionInclude p k) :=
  SSetW.IsWeakEquivalence.of_comp_left (inversePairMayGradeSubdivision_weak p k)
    ((selfEqRankBarSubdivisionInclude_first p k).symm ▸
      (firstVertexMap_weak (B p k)).comp (selfEqRankMonoidInversePairGrade_weak p k))

def selfEqRankBarSubdivisionCoreStage : selfEqRankBarSubdivision p k ⟶
    originalPicardCoreDegreeFiber p (2 * (k : ℤ)) :=
  selfEqRankBarSubdivisionInclude p k ≫ originalMaySubdivisionCoreStage p k

end StableAdams.EvenPicardSpectrum.MayRectification
