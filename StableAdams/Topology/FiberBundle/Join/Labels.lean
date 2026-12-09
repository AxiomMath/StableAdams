module

public import StableAdams.Topology.FiberBundle.Join.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The active label of a point of a topological join

`labJ i` is the active label `g_i` of a point of `Join S G` in the subspace `{t_i > 0}`: it is the
label at `i` of any representative (`labJ_mk`), and it is continuous (`continuous_labJ`). Continuity
is proved from the open sets `labSet i U` of the Hausdorff argument: the preimage of `U` under
`labJ i` is the trace of `labSet i U` on `{t_i > 0}` (`labJ_mem_iff`). Every representative has
an index of positive weight (`exists_wt_pos`).
-/

open Set Topology unitInterval StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.TopJoin

variable {S : Set ℕ} {G G' G'' : Type u}

/-! ### The active label -/

theorem exists_mk_eq_of_pos {z : Join S G} {i : ℕ} (hz : 0 < wtJ z i) :
    ∃ p : Rep S G, mk p = z ∧ 0 < wt p i := by
  obtain ⟨p, rfl⟩ := mk_surjective z; exact ⟨p, rfl, hz⟩

/-- The active label `g_i` on `{t_i > 0}`. -/
def labJ (i : ℕ) (z : {z : Join S G // 0 < wtJ z i}) : G :=
  (exists_mk_eq_of_pos z.2).choose.2.1
    ⟨i, mem_of_wt_pos _ (exists_mk_eq_of_pos z.2).choose_spec.2⟩

/-- The active label is the label of any representative. -/
theorem labJ_mk (i : ℕ) (p : Rep S G) (h : 0 < wt p i) :
    labJ i ⟨mk p, h⟩ = p.2.1 ⟨i, mem_of_wt_pos p h⟩ := by
  have hs := (exists_mk_eq_of_pos (z := mk p) (i := i) h).choose_spec
  exact (rel_of_mk_eq hs.1).2 i _ _ hs.2

theorem labJ_mem_iff (i : ℕ) (U : Set G) (z : {z : Join S G // 0 < wtJ z i}) :
    labJ i z ∈ U ↔ z.1 ∈ labSet i U := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨p, rfl⟩ := mk_surjective z
  rw [labJ_mk i p hz, mk_mem_labSet_iff]
  exact ⟨fun h => ⟨_, hz, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- **The active label is continuous on `{t_i > 0}`.** -/
theorem continuous_labJ [TopologicalSpace G] (i : ℕ) : Continuous (labJ (S := S) (G := G) i) := by
  refine continuous_def.2 fun U hU => isOpen_induced_iff.2 ⟨labSet i U, isOpen_labSet i hU, ?_⟩
  ext z
  exact (labJ_mem_iff i U z).symm

/-! ### Positive weights -/

theorem exists_wt_pos (p : Rep S G) : ∃ i, ∃ _ : i ∈ p.1.1, 0 < wt p i := by
  obtain ⟨i, hi⟩ := suppRep_nonempty p
  rw [Finset.mem_filter] at hi
  exact ⟨i, hi.1, hi.2⟩

end StableAdams.ArithmeticFractureSquare.TopJoin
