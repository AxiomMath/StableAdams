module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClass
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SequentialMappingCone.OrderedStableSuspension
open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit Spectrum

variable (E : Spectrum.{u}) (q : ℤ)

theorem originalDegree (k : ℕ) :
    (stableS0 q + k : ℤ) + 2 = q + (stableN0 q + k : ℕ) := by
  unfold stableS0 stableN0
  omega

theorem stageClass_standard (k : ℕ) :
    stageClass E q (stableN0 q + k) (stableS0 q + k) (originalDegree q k) =
      colimit.ι (E.stableDiagram q) k := by
  rw [stageClass_at E q _ _ k rfl rfl _ rfl, eqToHom_refl, Category.id_comp]

end StableAdams.SequentialMappingCone.OrderedStableSuspension
