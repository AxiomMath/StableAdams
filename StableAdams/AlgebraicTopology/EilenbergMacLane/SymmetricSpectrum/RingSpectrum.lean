module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.Basic
public import StableAdams.CategoryTheory.Monoidal.Mod.Algebra.Monoid
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped DayFunctor

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp.RelSmash

variable (R : Type) [CommRing R]

instance coefficientSpectrumMonObj : MonObj (coefficientSpectrum R) :=
  inferInstanceAs (MonObj (AlgebraUnder.carrier (sphereGenerator R)))

instance coefficientSpectrumComm : IsCommMonObj (coefficientSpectrum R) :=
  inferInstanceAs (IsCommMonObj (AlgebraUnder.carrier (sphereGenerator R)))

theorem coefficientSpectrum_unit :
    (MonObj.one (X := coefficientSpectrum R)).hom = sphereGenerator R := rfl

theorem coefficientSpectrum_mul :
    relπ SymmetricSequence.sphere (coefficientSpectrum R) (coefficientSpectrum R) ≫
      (MonObj.mul (X := coefficientSpectrum R)).hom =
      MonObj.mul (X := coefficientSequence R) :=
  AlgebraUnder.quotient_multiplication (sphereGenerator R)

end StableAdams.EilenbergMacLaneRingSpectrum
