module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.FamilyEvaluation
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.VerticalEquivalenceFamilies

noncomputable section
universe u
attribute [-instance] CategoryTheory.catToReflQuiver

variable {E E' K : SSet.{u}}
    (p : E ⟶ CoCart.NFin.{u}) (q : E' ⟶ CoCart.NFin.{u})
    (hm : CoCart.IsSymMonPresentation p) (hn : CoCart.IsSymMonPresentation q)

def IsEquivalenceFamily (H : E ⊗ K ⟶ E') : Prop :=
  letI := hn.1.1
  letI := quasicategory_of_innerFibration q
  ∀ x : E _⦋0⦌, ∀ e : Δ[1] ⟶ K,
    QCat.IsEquivEdge (SSet.Edge.mk'
      (SSet.yonedaEquiv (RelativeCoreFamilies.vertical H x e)))

variable (H : E ⊗ K ⟶ E') (hH : H ≫ q = fst E K ≫ p)
    (horiz : ∀ k : K _⦋0⦌, ∀ e : Δ[1] ⟶ E,
      IsCoCartesian p e → IsCoCartesian q (e ≫ RelativeCoreFamilies.atVertex H k))
    (vert : IsEquivalenceFamily q hn H)

end
end StableAdams.PicardGammaSpace.VerticalEquivalenceFamilies
