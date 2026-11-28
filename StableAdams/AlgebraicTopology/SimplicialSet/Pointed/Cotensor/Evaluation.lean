module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

/-- Simultaneous evaluation at the parameter of the actual pointed cotensor. -/
def cotensorEvaluationFamily (L : SSet.{u}) (A : PtSSet.{u}) :
    smash (plus.obj L) (ptCotensor L A) ⟶ A :=
  uncurry (𝟙 _)

end StableAdams.EvenPicardSpectrum.MayRectification
