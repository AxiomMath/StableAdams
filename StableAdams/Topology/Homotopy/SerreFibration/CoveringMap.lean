module

public import Mathlib.Topology.Covering.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import StableAdams.Topology.Homotopy.SerreFibration.LocalProductTrivialization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Covering maps are Serre fibrations

**`serre_of_covering`**: a covering map is a Serre fibration (its evenly covered neighbourhoods
are product trivializations with discrete, possibly varying, fibres; `serre_of_PT`).
-/

noncomputable section

open Set unitInterval StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- **Covering maps are Serre fibrations.** -/
theorem serre_of_covering {f : E → B} (hf : IsCoveringMap f) :
    IsSerreFibration ⟨f, hf.continuous⟩ := by
  refine serre_of_PT.{u, v, u} fun b => ?_
  obtain ⟨_, U, hbU, hU, -, H, hH⟩ := hf b
  refine ⟨⟨U, hU, f ⁻¹' {b}, inferInstance, H.symm, fun y => ?_⟩, hbU⟩
  have := hH (H.symm y)
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
