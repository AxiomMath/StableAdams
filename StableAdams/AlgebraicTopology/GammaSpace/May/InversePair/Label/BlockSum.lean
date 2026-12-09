module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.FixedSmashData
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.FixedSmashData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {P : FixedSmashData.{u}} {ι : Type} {a b : ι → P.Obj}

def orderedLabel {r : ι → ℕ} (g : ∀ i, P.M (r i)) :
    (l : List ι) → P.M ((l.map r).sum)
  | [] => 1
  | i :: l => P.tM _ _ (g i) (orderedLabel g l)

end StableAdams.EvenPicardSpectrum.MayRectification
