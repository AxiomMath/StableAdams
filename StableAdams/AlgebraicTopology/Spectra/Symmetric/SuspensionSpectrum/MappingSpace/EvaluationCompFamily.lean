module

import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplexProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Multiplicativity
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

open private nativeSpectrumFamily_atCommonParameter from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplexProduct

private theorem pointed_eval_then_family {L : SSet.{0}} {A B : PtSSet.{0}}
    (g : smash (plus.obj L) A ⟶ B) :
    familyComp (cotensorEvaluationFamily L A) g = familyPostEvaluation g := by
  refine NatTrans.ext (funext fun U => PointedSmash.hom_ext fun t x => ?_)
  cases t <;> rfl

/-- Evaluating a free cotensor and then applying the label at the same parameter
is the labelled cotensor family of the mixed crossing. -/
theorem nativeSpectrumCotensorEvaluation_then_label {K L : SSet.{0}} {A B : PtSSet.{0}}
    (j : K ⟶ L) (g : smash (plus.obj L) A ⟶ B) :
    lift (j ≫ nativeSpectrumCotensorEvaluation L A) (j ≫ nativeSpectrumFamily g) ≫
        eComp SSet.{0} ((Lfree 0).obj (ptCotensor L A)) ((Lfree 0).obj A) ((Lfree 0).obj B) =
      j ≫ nativeSpectrumFamily (familyPostEvaluation g) := by
  rw [← pointed_eval_then_family g, nativeSpectrumFamily_atCommonParameter]
  simp only [nativeSpectrumCotensorEvaluation, ← Category.assoc, comp_lift, Category.comp_id, lift_map]

private theorem evalPair {K B C D : SSet.{0}} (f : K ⟶ B) (g : K ⟶ C)
    (μ : B ⊗ C ⟶ D) (h : K ⟶ D)
    (e : lift ((𝟙 K) ≫ f) ((𝟙 K) ≫ g) ≫ μ = (𝟙 K) ≫ h)
    (U : SimplexCategoryᵒᵖ) (t : K.obj U) :
    h.app U t = μ.app U (f.app U t, g.app U t) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app e U) t).symm

set_option backward.isDefEq.respectTransparency false in
theorem nativeSpectrumCotensorEvaluation_then_label_app {L : SSet.{0}} {A B : PtSSet.{0}}
    (g : smash (plus.obj L) A ⟶ B) (U : SimplexCategoryᵒᵖ) (t : L.obj U) :
    (nativeSpectrumFamily (familyPostEvaluation g)).app U t =
      (eComp SSet.{0} ((Lfree 0).obj (ptCotensor L A)) ((Lfree 0).obj A) ((Lfree 0).obj B)).app U
        ((nativeSpectrumCotensorEvaluation L A).app U t, (nativeSpectrumFamily g).app U t) :=
  evalPair (nativeSpectrumCotensorEvaluation L A) (nativeSpectrumFamily g)
    (eComp SSet.{0} ((Lfree 0).obj (ptCotensor L A)) ((Lfree 0).obj A) ((Lfree 0).obj B))
    (nativeSpectrumFamily (familyPostEvaluation g))
    (nativeSpectrumCotensorEvaluation_then_label (𝟙 L) g) U t

end StableAdams.EvenPicardSpectrum.MayRectification
