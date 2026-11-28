module

public import StableAdams.AlgebraicTopology.Picard.Spectrum.Basic
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Picard.Spectrum.EquivalenceFamily

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.PicardCoreToGammaLevelOne

noncomputable section
universe u
attribute [-instance] CategoryTheory.catToReflQuiver

variable {E E' K K' : SSet.{u}}
    (p : E ⟶ CoCart.NFin.{u}) (q : E' ⟶ CoCart.NFin.{u})
    (hm : CoCart.IsSymMonPresentation p) (hn : CoCart.IsSymMonPresentation q)
    (H : E ⊗ K ⟶ E') (hH : H ≫ q = fst E K ≫ p)
    (horiz : ∀ k : K _⦋0⦌, ∀ e : Δ[1] ⟶ E,
      IsCoCartesian p e → IsCoCartesian q (e ≫ RelativeCoreFamilies.atVertex H k))
    (vert : VerticalEquivalenceFamilies.IsEquivalenceFamily q hn H)

def originalToGamma : InvertibleFiberCore.invertibleCore p hm ⟶ (PicardSpectrum.gamma p hm).level 1 :=
  (InvertibleFiberCore.unitFibreIso p hm).inv ≫
    PicardSpecial.fibreIncl (InvertiblePresentation.projection p hm) 1 ≫
    (GammaNormalize.quotientMap
      (PicardGamma.diagram (InvertiblePresentation.projection p hm))).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)

theorem originalToGamma_zero :
    originalToGamma p hm ≫ PicardSpectrum.zeroUnit p hm = PicardSpectrum.invertibleCoreToZero p hm := by
  simp only [originalToGamma, PicardSpectrum.invertibleCoreToZero,
    PicardSpectrum.unitFibreToZero, Category.assoc]
  rfl

end

end StableAdams.PicardGammaSpace.PicardCoreToGammaLevelOne
