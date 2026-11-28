module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open scoped Topology.Homotopy Simplicial

namespace StableAdams.LevelToStableHomotopyGroup

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

universe u
noncomputable section

def positiveOrderedEquiv {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) (n k : ℕ) :
    HomotopyGroup (Fin (k + 1)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n) ≃*
      Multiplicative (E.stableHomotopyGroup (orderedDegree n (k + 1))) :=
  { Equiv.ofBijective (fun a => Multiplicative.ofAdd (levelToOrdered E n (k + 1) a))
      (Multiplicative.ofAdd.bijective.comp (levelToOrdered_bijective hE n (k + 1))) with
    map_mul' := levelToOrdered_mul E n k }

end
end StableAdams.LevelToStableHomotopyGroup
