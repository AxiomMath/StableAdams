module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Restriction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem cotensorRestriction_comp {K L M : SSet.{0}} (f : K ⟶ L) (g : L ⟶ M)
    (A : PtSSet.{0}) :
    cotensorRestriction (f ≫ g) A =
      cotensorRestriction g A ≫ cotensorRestriction f A := by
  unfold cotensorRestriction
  rw [CategoryTheory.Functor.map_comp]
  exact (PointedTwoPathCone.PtCone.mapPre_comp _ _ _).symm

end StableAdams.EvenPicardSpectrum.MayRectification
