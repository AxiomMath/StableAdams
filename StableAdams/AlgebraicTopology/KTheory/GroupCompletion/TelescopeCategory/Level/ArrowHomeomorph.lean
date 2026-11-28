module

public import Mathlib.Topology.Constructions
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity into a sigma space along a locally constant index

* **`continuous_sigma_of_index`**: a map into a `ℕ`-indexed sigma space is continuous as soon as it
  is continuous on each fibre of a continuous (locally constant) function `g : X → ℕ`.
-/

noncomputable section

open CategoryTheory Matrix Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Continuity into a sigma space along a locally constant index.** -/
theorem continuous_sigma_of_index {X : Type*} [TopologicalSpace X] {β : ℕ → Type*} [∀ i, TopologicalSpace (β i)]
    (g : X → ℕ) (hg : Continuous g) (F : X → Σ i, β i) (hloc : ∀ i, ContinuousOn F {x | g x = i}) :
    Continuous F :=
  continuous_iff_continuousAt.2 fun x =>
    (hloc (g x)).continuousAt (IsOpen.mem_nhds (hg.isOpen_preimage {g x} (isOpen_discrete _)) rfl)

variable (k : ℕ)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
