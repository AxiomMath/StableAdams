module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Picard.Spectrum.TotalSpace
public import StableAdams.AlgebraicTopology.Picard.Spectrum.ZeroSpaceComponents
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Components

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification PrefixSlice

namespace StableAdams.PicardGammaSpace.RelativeCoreFamilies

noncomputable section
universe u

variable {E E' B B' K : SSet.{u}} (p : E ⟶ B) (q : E' ⟶ B')
    [InnerFibration q] [B'.Quasicategory] [E'.Quasicategory]

def atVertex (H : E ⊗ K ⟶ E') (k : K _⦋0⦌) : E ⟶ E' :=
  lift (𝟙 E) (SSet.const k) ≫ H

def vertical (H : E ⊗ K ⟶ E') (x : E _⦋0⦌) (e : Δ[1] ⟶ K) : Δ[1] ⟶ E' :=
  lift (SSet.const x) e ≫ H

end
end StableAdams.PicardGammaSpace.RelativeCoreFamilies
