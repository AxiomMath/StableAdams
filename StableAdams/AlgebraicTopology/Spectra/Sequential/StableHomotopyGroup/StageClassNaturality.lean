module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClass
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.StageClassColimit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
open PtSSet Spectrum StableAdams.SequentialMappingCone.OrderedStableSuspension StableAdams.GammaSpaceHomotopyTheory.Whitehead
open StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.TwoEdgeCircle

def stageMap {E F : Spectrum.{u}} (f : E ⟶ F) (n d : ℕ) :
    stObj E n d ⟶ stObj F n d :=
  AddCommGrpCat.ofHom (Spectrum.levelHom f n d).toAdditive

theorem stageClass_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (q : ℤ) (n d : ℕ) (h : (d : ℤ) + 2 = q + n) :
    stageClass E q n d h ≫ Spectrum.stableHomotopyGroupMap f q =
      stageMap f n d ≫ stageClass F q n d h := by
  obtain ⟨hn, hd⟩ := originalIndex q n d h
  generalize hk : n - stableN0 q = k at hn hd
  have hn' : n = stableN0 q + k := hn.symm
  have hd' : d = stableS0 q + k := hd.symm
  subst n d
  rw [stageClass_standard, stageClass_standard]
  exact ι_colimMap (Spectrum.stableDiagramMap f q) k

end StableAdams.TwoEdgeCircle
