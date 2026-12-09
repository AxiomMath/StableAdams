module

public import StableAdams.Geometry.ComplexAnalytic.Unibranch.IdempotentOfGermRing
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalUnibranch
public import StableAdams.Analysis.Complex.Polydisc.Osgood
public import StableAdams.Geometry.ComplexAnalytic.Unibranch.NormalPoint
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal points are unibranch, from the germ ring inputs

`normalUnibranch_of_germRing (hSA) (h)` proves the unchanged predicate `Artin.NormalUnibranch`
from two premises:
* `SCV.SeriesAnalytic`, the Hironaka series interface;
* `GermRingInputs`: `anGermAt y₀` is a UFD, flat over `ℂ[y]`, and prime polynomials stay
  squarefree in it.
-/

noncomputable section

open CategoryTheory StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

open AnalyticLocal Artin

/-- **Normal points are analytically unibranch**, from the germ ring inputs. -/
theorem normalUnibranch_of_germRing (hSA : SCV.SeriesAnalytic) (h : GermRingInputs) :
    Artin.NormalUnibranch :=
  normalUnibranch_of_analyticIdem hSA (analyticIdem_of_germRing h)

end AnalyticNormal

end StableAdams.EtaleHomotopyType
