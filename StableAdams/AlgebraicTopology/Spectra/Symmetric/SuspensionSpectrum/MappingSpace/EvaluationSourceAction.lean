module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Multiplicativity
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.EvaluationCompFamily
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHomVerticalEdge
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory SimplicialCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
set_option backward.isDefEq.respectTransparency false

private theorem family_right_unit {L : SSet.{0}} {A B : PtSSet.{0}} (f : smash (plus.obj L) A ⟶ B) :
    familyComp f (ignoreFamilyParameter L B) = f :=
  NatTrans.ext (funext fun U => PointedSmash.hom_ext fun t x => by
    cases t with
    | none =>
      erw [PointedSmash.mk_point_left]
      exact ((familyComp f (ignoreFamilyParameter L B)).app U).map_point.trans (f.app U).map_point.symm
    | some _ => rfl)

private theorem pull_ignore {K L : SSet.{0}} (i : K ⟶ L) (B : PtSSet.{0}) :
    smashMap (plus.map i) (𝟙 B) ≫ ignoreFamilyParameter L B = ignoreFamilyParameter K B :=
  NatTrans.ext (funext fun U => PointedSmash.hom_ext fun t _ => by cases t <;> rfl)

private theorem comp_arrow_app {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    {A B D : C} (i : A ⟶ B) {U : SimplexCategoryᵒᵖ} (v : (sHom B D).obj U) :
    (((sHomFunctor C).map i.op).app D).app U v =
      (eComp SSet.{0} A B D).app U ((eHomEquiv SSet.{0} i).app U PUnit.unit,v) := rfl

private theorem precomp_at {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    {K L : SSet.{0}} {A B D : C} (i : K ⟶ L) (f : A ⟶ B) (F : L ⟶ sHom A D) (G : K ⟶ sHom B D)
    (h : i ≫ F = G ≫ ((sHomFunctor C).map f.op).app D) (U : SimplexCategoryᵒᵖ) (t : K.obj U) :
    F.app U (i.app U t) = (eComp SSet.{0} A B D).app U ((eHomEquiv SSet.{0} f).app U PUnit.unit, G.app U t) := by
  have e : F.app U (i.app U t) = (((sHomFunctor C).map f.op).app D).app U (G.app U t) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h U) t
  exact e.trans (comp_arrow_app (C := C) (D := D) f (G.app U t))

set_option maxHeartbeats 900000 in
theorem nativeSpectrumEvaluation_sourceAction_app {K L : SSet.{0}} (i : K ⟶ L) {A B : PtSSet.{0}}
    (f : smash (plus.obj L) A ⟶ B) (U : SimplexCategoryᵒᵖ) (t : K.obj U) :
    (eComp SSet.{0} ((Lfree 0).obj (ptCotensor L A)) ((Lfree 0).obj A) ((Lfree 0).obj B)).app U
      ((nativeSpectrumCotensorEvaluation L A).app U (i.app U t), (nativeSpectrumFamily f).app U (i.app U t)) =
    (eComp SSet.{0} ((Lfree 0).obj (ptCotensor L A)) ((Lfree 0).obj (ptCotensor K B)) ((Lfree 0).obj B)).app U
      ((eHomEquiv SSet.{0} ((Lfree 0).map (cotensorPostAction f ≫ cotensorRestriction i B))).app U PUnit.unit,
        (nativeSpectrumCotensorEvaluation K B).app U t) := by
  have e := nativeSpectrumFamily_sourceSplit i f (ignoreFamilyParameter L B)
  rw [family_right_unit, pull_ignore, familyPostEvaluation_ignoreFamilyParameter] at e
  refine (nativeSpectrumCotensorEvaluation_then_label_app f U (i.app U t)).symm.trans ?_
  exact precomp_at (C := SymmetricSpectrum) (A := (Lfree 0).obj (ptCotensor L A))
    (B := (Lfree 0).obj (ptCotensor K B)) (D := (Lfree 0).obj B) i
    ((Lfree 0).map (cotensorPostAction f ≫ cotensorRestriction i B))
    (nativeSpectrumFamily (familyPostEvaluation f)) (nativeSpectrumCotensorEvaluation K B) e U t

end StableAdams.EvenPicardSpectrum.MayRectification
