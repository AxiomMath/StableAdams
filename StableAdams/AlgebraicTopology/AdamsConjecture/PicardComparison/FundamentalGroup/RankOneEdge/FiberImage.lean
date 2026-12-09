module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.InitialSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TerminalSubdivisionEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.FiberImageEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.LaxTop
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.LocalizedTop
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TerminalFiberArrow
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
private abbrev localize (p : ℕ) := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem nativeMaylocalizedFiber_image_eq (p : ℕ) (h : MayOperatorBarGrothLaws X)
    {s t : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t)
    (e : mayOperatorBarGrothObj X s ⟶ mayOperatorBarGrothObj X t)
    (hf : mayOperatorBarGrothArrow X f = e)
    (hb : Arrow.mk e.base = Arrow.mk (𝟙 (CoCart.pt.{1} 1)))
    (ht : let b := (mayOperatorBarGrothObj X t).base
      HEq (topv ((mayOperatorBarSpectrumOverBase X p h).left.app d₁ (ComposableArrows.mk₁ f)))
        (((localize p).app b).app d₁ (ComposableArrows.mk₁ e.fiber))) :
    let b := (mayOperatorBarGrothObj X t).base
    (mayOperatorBarSpectrumOverBase X p h).left.app d₁ (ComposableArrows.mk₁ f) =
      (fiberIncl (specY (WJp p)) b).app d₁
        (((localize p).app b).app d₁ (ComposableArrows.mk₁ e.fiber)) := by
  subst e
  have hB : (mayOperatorBarGrothObj X t).base = CoCart.pt.{1} 1 := congrArg Arrow.right hb
  exact nativeMaylocalizedFiber_image X p h f
    (hb.trans (congrArg (fun b ↦ Arrow.mk (𝟙 b)) hB.symm)) ht

variable (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev s := mayF4BarEdge X J g

theorem mayF4TerminalFiberImage (p : ℕ) (h : MayOperatorBarGrothLaws X) :
    let b := (mayOperatorBarGrothObj X (terminalVertexElement (s X J g))).base
    let e := mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 0) (s X J g)
    (mayOperatorBarSpectrumOverBase X p h).left.app d₁ (mayF4SubdivisionEdge X J g) =
      (fiberIncl (specY (WJp p)) b).app d₁
        (((localize p).app b).app d₁ (ComposableArrows.mk₁ e.fiber)) :=
  nativeMaylocalizedFiber_image_eq X p h (terminalVertexArrow (s X J g)) _
    (mayF4NativeGrothArrow X J g) (mayF4NativeGrothArrowAt_base X J g (SimplexCategory.δ (n := 0) 0))
    (mayF4LocalizedTop_terminal X J g p h)

theorem mayF4InitialFiberImage (p : ℕ) (h : MayOperatorBarGrothLaws X) :
    let b := (mayOperatorBarGrothObj X (initialVertexElement (s X J g))).base
    let e := mayOperatorBarGrothArrowAt X (SimplexCategory.δ (n := 0) 1) (s X J g)
    (mayOperatorBarSpectrumOverBase X p h).left.app d₁ (mayF4InitialSubdivisionEdge X J g) =
      (fiberIncl (specY (WJp p)) b).app d₁
        (((localize p).app b).app d₁ (ComposableArrows.mk₁ e.fiber)) :=
  nativeMaylocalizedFiber_image_eq X p h (initialVertexArrow (s X J g)) _
    (mayF4NativeGrothArrow_initial X J g)
    (mayF4NativeGrothArrowAt_base X J g (SimplexCategory.δ (n := 0) 1))
    (mayF4LocalizedTop_initial X J g p h)

end StableAdams.EvenPicardSpectrum.MayRectification
