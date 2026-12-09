module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.FreeSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open scoped Topology.Homotopy

namespace StableAdams.MappingTorusLoopClass

open PtSSet Spectrum

universe u

theorem iterLoopClass_eq_of_loopHomotopic (spectrum : Spectrum.{u})
    {vertex : |toSSet.obj (spectrum.E 0)|} {first second : Path vertex vertex}
    (homotopy : first.Homotopic second) (stage : ℕ) :
    iterLoopClass spectrum first stage = iterLoopClass spectrum second stage := by
  induction stage with
  | zero =>
    obtain ⟨relative⟩ := homotopy
    apply Quotient.sound
    apply pathCube_homotopic
    exact relative.map ⟨_, (genLoopHomeoOfIsEmpty (Fin 0) (spectrum.rb 0)).symm.continuous⟩
  | succ stage inductionHypothesis =>
    rw [iterLoopClass_succ, iterLoopClass_succ, inductionHypothesis]

theorem stableTrace_eq_of_loopHomotopic (spectrum : Spectrum.{u})
    {vertex : |toSSet.obj (spectrum.E 0)|} {first second : Path vertex vertex}
    (homotopy : first.Homotopic second) :
    stableTrace spectrum first = stableTrace spectrum second := by
  unfold stableTrace stableStage translatedStage
  rw [iterLoopClass_eq_of_loopHomotopic spectrum homotopy]

end StableAdams.MappingTorusLoopClass
