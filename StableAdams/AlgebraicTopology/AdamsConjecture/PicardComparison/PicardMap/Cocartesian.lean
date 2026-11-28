module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LaxConeCocartesian
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem grothWeak_compEq (p : ℕ) {a b c : labelledSpectrumTotal}
    (f : a ⟶ b) (hc : b = c) (hf : WSD (WCW (WJp p)) f.fiber) :
    WSD (WCW (WJp p)) (f ≫ eqToHom hc : a ⟶ c).fiber := by
  subst c
  rw [eqToHom_refl, Category.comp_id]
  exact hf

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem mayOperatorBarGrothArrow_WSD (p : ℕ) {s t : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t) :
    WSD (WCW (WJp p)) (mayOperatorBarGrothArrow X f).fiber :=
  grothWeak_compEq p _ _ (mayOperatorBarRetaggedArrow_WSD X p f.down.hom.unop s.objDown.2)

private theorem laxConeOfGrothFunctor_WSD {D : Type 1} [SmallCategory D]
    (p : ℕ) (G : D ⥤ labelledSpectrumTotal)
    (T : D ⥤ CoCart.FinS.{1}) (h : G ⋙ Grothendieck.forget (pushCat.{0, 1} CofSp) = T)
    (hG : ∀ {s t} (f : s ⟶ t), WSD (WCW (WJp p)) (G.map f).fiber) :
    ∀ {s t} (f : s ⟶ t), WSD (WCW (WJp p))
      ((h ▸ laxConeOfGrothFunctor G : LaxCone (T ⋙ pushCat.{0, 1} CofSp)).φ f) := by
  subst T
  exact hG

theorem mayOperatorBarLaxCone_WSD (p : ℕ) (h : MayOperatorBarGrothLaws X)
    {s t : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t) :
    WSD (WCW (WJp p)) ((mayOperatorBarLaxCone X h).φ f) :=
  laxConeOfGrothFunctor_WSD p (mayOperatorBarGrothFunctor X h) (firstTag (mayOperatorBarTag X))
    (mayOperatorBarGrothFunctor_base X h) (mayOperatorBarGrothArrow_WSD X p) f

theorem mayOperatorBarSpectrumOverBase_coCartesian (p : ℕ) (h : MayOperatorBarGrothLaws X)
    (e : (Δ[1] : SSet.{1}) ⟶ nerve (simplexCategoryOf (mayOperatorBar X))) :
    StableAdams.SectionedFibrationClassification.PrefixSlice.IsCoCartesian (proj (specY (WJp p)))
      (e ≫ (mayOperatorBarSpectrumOverBase X p h).left) :=
  spectrumOverTagOfLax_isCoCartesian (firstTag (mayOperatorBarTag X)) p
    (mayOperatorBarLaxCone X h) (mayOperatorBarLaxCone_WSD X p h) e

end StableAdams.EvenPicardSpectrum.MayRectification
