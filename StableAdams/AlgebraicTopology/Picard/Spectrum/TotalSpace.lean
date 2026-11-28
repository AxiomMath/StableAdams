module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Presentation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.PicardRelativeCore

noncomputable section
universe u

abbrev total {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})
    (hm : CoCart.IsSymMonPresentation p) :=
  (RelativeCore.relativeCore
    (FullMonoidal.projection (InvertiblePresentation.coreProjection p)
      (InvertiblePicard.P (InvertiblePresentation.coreProjection p)
        (InvertiblePresentation.core_left p hm)
        (InvertiblePresentation.core_monoidal p hm))) : SSet.{u})

variable {E E' E'' : SSet.{u}}
    (p : E ⟶ CoCart.NFin.{u}) (q : E' ⟶ CoCart.NFin.{u})
    (hm : CoCart.IsSymMonPresentation p) (hn : CoCart.IsSymMonPresentation q)
    (F : E ⟶ E') (hF : F ≫ q = p)
    (hc : ∀ e : Δ[1] ⟶ E, IsCoCartesian p e → IsCoCartesian q (e ≫ F))

end
end StableAdams.PicardGammaSpace.PicardRelativeCore
