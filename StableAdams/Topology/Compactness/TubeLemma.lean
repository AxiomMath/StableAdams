module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# A compact tube lemma for nonzero complex families

For a continuous scalar family on a product with compact first factor, the
set of second-coordinate parameters at which every first-coordinate value is
nonzero is open.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous complex family stays nonzero uniformly in a compact spatial
variable on an open set of parameters. -/
theorem isOpen_forall_ne_zero_of_compact [CompactSpace X]
    (F : X × Y → ℂ) (hF : Continuous F) :
    IsOpen {y : Y | ∀ x : X, F (x, y) ≠ 0} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  let U : Set (X × Y) := {z | F z ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hF continuous_const
  have hbase : (Set.univ : Set X) ×ˢ ({y} : Set Y) ⊆ U := by
    intro z hz
    rcases z with ⟨x, t⟩
    change x ∈ Set.univ ∧ t ∈ ({y} : Set Y) at hz
    rcases hz with ⟨_, ht⟩
    have hty : t = y := Set.mem_singleton_iff.mp ht
    subst t
    exact hy x
  obtain ⟨u, v, hu, hv, hXu, hyv, hprod⟩ :=
    generalized_tube_lemma (s := (Set.univ : Set X))
      isCompact_univ isCompact_singleton hU hbase
  refine ⟨v, ?_, hv, hyv (by simp)⟩
  intro t ht x
  exact hprod ⟨hXu (Set.mem_univ x), ht⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
