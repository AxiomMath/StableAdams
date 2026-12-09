module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open scoped Topology.Homotopy Simplicial

namespace StableAdams.LevelToStableHomotopyGroup

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum


universe u
noncomputable section

def degreeEquiv (E : Spectrum.{u}) {q r : ℤ} (h : q = r) :
    E.stableHomotopyGroup q ≃+ E.stableHomotopyGroup r := by
  subst r
  exact AddEquiv.refl _

end
end StableAdams.LevelToStableHomotopyGroup
