module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.FreeSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of the ordered trace at any realized vertex

A fixed-endpoint path homotopy passes through the actual suspension-loop stages, their
normalization and front shift, and the original stable colimit. No basepoint identification is used.
-/

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.StableTracePathHomotopy

universe u
variable (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|} {p q : Path x x}

/-- The supplied endpoint-fixed homotopy follows the literal iterated suspension-loop maps. -/
def iterLoopHomotopy (H : p.Homotopy q) (n : ℕ) :
    (iterLoop E p n).Homotopy (iterLoop E q n) := match n with
  | 0 => H.map ⟨(genLoopHomeoOfIsEmpty (Fin 0) (E.rb 0)).symm,
      (genLoopHomeoOfIsEmpty (Fin 0) (E.rb 0)).symm.continuous⟩
  | n + 1 => (iterLoopHomotopy H n).map (suspensionLoops E n n)

/-- Every stage class agrees at the actual iterated image of the original vertex. -/
theorem iterLoopClass_homotopy (H : p.Homotopy q) (n : ℕ) :
    iterLoopClass E p n = iterLoopClass E q n :=
  Quotient.sound (pathCube_homotopic (iterLoopHomotopy E H n))

/-- Normalization and front shift preserve the equality of the arbitrary-vertex path classes. -/
theorem translatedStage_homotopy (H : p.Homotopy q) (n : ℕ) :
    translatedStage E p n = translatedStage E q n := by
  unfold translatedStage
  rw [iterLoopClass_homotopy E H]

/-- The original ordered stable trace is invariant under path homotopy at any realized vertex. -/
theorem stableTrace_homotopy (H : p.Homotopy q) :
    stableTrace E p = stableTrace E q := by
  unfold stableTrace stableStage
  rw [translatedStage_homotopy E H]

/-- Existence of a fixed-endpoint path homotopy suffices; no connectivity is required. -/
theorem stableTrace_homotopic (H : Path.Homotopic p q) :
    stableTrace E p = stableTrace E q := by
  obtain ⟨H⟩ := H
  exact stableTrace_homotopy E H

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.StableTracePathHomotopy
