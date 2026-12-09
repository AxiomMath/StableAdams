module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.LineStabilization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The virtual rank of a homotopy class of maps to the telescope

For a compact space `X`:

* `vrank_homotopic`: homotopic maps `X → T` have the same pointwise virtual rank;
* `tvrank : TCls X → (X → ℤ)`, the virtual rank of a homotopy class.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-! ### Virtual rank -/

theorem vrank_homotopic {F G : C(X, Tel)} (h : F.Homotopic G) : vrank ∘ F = vrank ∘ G := by
  obtain ⟨H⟩ := h
  funext x
  have hc : Continuous fun t : unitInterval => vrank (H (t, x)) :=
    continuous_vrank.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simpa [H.apply_zero, H.apply_one] using this

/-- The virtual rank of a homotopy class of maps to the telescope. -/
def tvrank : TCls X → X → ℤ := Quotient.lift (fun F : C(X, Tel) => vrank ∘ F) fun _ _ h => vrank_homotopic h

end StableAdams.ConnectiveComplexKTheory.KGeom
