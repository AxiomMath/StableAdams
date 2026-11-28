module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.InitialSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TerminalSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.PresentationMap
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.LaxTop
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseProjection
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌

private abbrev CofDiagram := pushCat.{0, 1} CofSp

private abbrev localize (p : ℕ) := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)

theorem spectrumOverTagOfLax_top {A : Type 1} [SmallCategory A]
    (T : A ⥤ CoCart.FinS.{1}) (p : ℕ) (L : LaxCone (T ⋙ CofDiagram))
    (c : ComposableArrows A 1) :
    topv ((spectrumOverTagOfLax T p L).app d₁ c) =
      ((localize p).app (T.obj (c.obj (Fin.last 1)))).app d₁ (topv (laxSimp L c)) := by
  let z := relNerveAlongSimp T (NF CofDiagram) (laxSimp L c)
  change topv (mapY (localize p) z) = _
  exact topv_mapY (localize p) z

private theorem localizedTop_arrow {b b' : CoCart.FinS.{1}} (p : ℕ) (h : b = b')
    (x : ComposableArrows (CofDiagram.obj b) 1) {s t : CofDiagram.obj b'} (f : s ⟶ t)
    (he : HEq (Arrow.mk x.hom) (Arrow.mk f)) :
    HEq (((localize p).app b).app d₁ x)
      (((localize p).app b').app d₁ (ComposableArrows.mk₁ f)) := by
  cases h
  obtain ⟨hS, hT, hM⟩ := (Arrow.mk_eq_mk_iff _ _).mp (eq_of_heq he)
  exact heq_of_eq (congrArg (((localize p).app b).app d₁)
    (ComposableArrows.ext₁ hS hT hM))

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev s := mayF4BarEdge X J g

theorem mayF4LocalizedTop_terminal (p : ℕ) (h : MayOperatorBarGrothLaws X) :
    HEq (topv (((mayOperatorBarSpectrumOverBase X p h).left).app d₁ (mayF4SubdivisionEdge X J g)))
      (((localize p).app (mayOperatorBarGrothObj X (terminalVertexElement (s X J g))).base).app d₁
        (ComposableArrows.mk₁ (mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 0) (s X J g)).fiber)) := by
  change HEq (topv ((spectrumOverTagOfLax _ p _).app d₁ (mayF4SubdivisionEdge X J g))) _
  refine (heq_of_eq (spectrumOverTagOfLax_top _ p _ (mayF4SubdivisionEdge X J g))).trans ?_
  exact localizedTop_arrow p (mayOperatorBarGrothObj_base X (terminalVertexElement (s X J g))).symm
    _ _ (mayF4LaxTop_terminal X J g h)

theorem mayF4LocalizedTop_initial (p : ℕ) (h : MayOperatorBarGrothLaws X) :
    HEq (topv (((mayOperatorBarSpectrumOverBase X p h).left).app d₁ (mayF4InitialSubdivisionEdge X J g)))
      (((localize p).app (mayOperatorBarGrothObj X (initialVertexElement (s X J g))).base).app d₁
        (ComposableArrows.mk₁ (mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 1) (s X J g)).fiber)) := by
  change HEq (topv ((spectrumOverTagOfLax _ p _).app d₁ (mayF4InitialSubdivisionEdge X J g))) _
  refine (heq_of_eq (spectrumOverTagOfLax_top _ p _ (mayF4InitialSubdivisionEdge X J g))).trans ?_
  exact localizedTop_arrow p (mayOperatorBarGrothObj_base X (initialVertexElement (s X J g))).symm
    _ _ (mayF4LaxTop_initial X J g h)

end StableAdams.EvenPicardSpectrum.MayRectification
