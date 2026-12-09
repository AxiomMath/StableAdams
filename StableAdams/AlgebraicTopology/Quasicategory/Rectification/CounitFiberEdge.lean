module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Counit
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CounitHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌

theorem counit_LBf_fiber {K : SSet.{1}} {π : K ⟶ CoCart.NFin.{1}}
    {Y : CoCart.FinS.{1} ⥤ SSet.{1}} (a : K ⟶ RelNerve.RN Y)
    (ha : a ≫ RelNerve.proj Y = π) (b : CoCart.FinS.{1}) (c : K _⦋1⦌)
    (x : (Y.obj b) _⦋1⦌) (h : (π.app d₁ c).obj (Fin.last 1) = b)
    (hβ : a.app d₁ c = (RelNerve.fiberIncl Y b).app d₁ x) :
    (CommaRect.counitApp Y b).app d₁
      ((CommaRect.LBf a ha b).app d₁ (CommaRect.ofPair π c (eqToHom h))) = x := by
  refine (congrArg (fun y ↦ (CommaRect.counitApp Y b).app d₁ y)
    (CommaRect.LBf_ofPair a ha c (eqToHom h))).trans ?_
  have hpair :
      CommaRect.ofPair (RelNerve.proj Y) (a.app d₁ c)
        (eqToHom (congrArg (fun y : ComposableArrows _ 1 ↦ y.obj (Fin.last 1))
          (congrArg (fun F ↦ F.app d₁ c) ha)) ≫ eqToHom h) =
        CommaRect.secFun Y b x := by
    apply CommaRect.ofPair_eq_of Y b hβ
    rw [eqToHom_trans]
    exact (Category.comp_id _).symm
  refine (congrArg (fun y ↦ (CommaRect.counitApp Y b).app d₁ y) hpair).trans ?_
  have hsec := congrArg (fun f : Y.obj b ⟶ Y.obj b ↦ f.app d₁ x)
    (CommaRect.secC_counit Y b)
  change (CommaRect.counitApp Y b).app d₁ (CommaRect.secFun Y b x) = x at hsec
  exact hsec

end StableAdams.EvenPicardSpectrum.MayRectification
