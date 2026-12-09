module

public import StableAdams.Combinatorics.Quiver.SignedWalk
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Quiver StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath
open scoped SimpleGraph

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex

/-- Even vertices index sources of the two parallel arrows and odd vertices their targets. -/
@[ext] structure Vertex where
  coord : ℤ
  deriving DecidableEq, Inhabited

instance : Quiver.{0} Vertex where
  Hom a b := PLift (a.coord % 2 = 0 ∧ (b.coord = a.coord+1 ∨ a.coord = b.coord+1))

private abbrev graph := undirected Vertex

theorem adjacent_iff (a b : Vertex) :
    graph.Adj a b ↔ b.coord = a.coord+1 ∨ a.coord = b.coord+1 := by
  constructor
  · intro hadj
    rcases hadj.2 with h | h
    · obtain ⟨e⟩ := h
      exact e.down.2
    · obtain ⟨e⟩ := h
      exact e.down.2.symm
  · intro h
    have ne : a ≠ b := by rintro rfl; omega
    refine ⟨ne, ?_⟩
    by_cases even : a.coord % 2 = 0
    · exact Or.inl ⟨⟨even, h⟩⟩
    · exact Or.inr ⟨⟨by omega, h.symm⟩⟩

private theorem steps (k : ℤ) (n : ℕ) : graph.Reachable ⟨k⟩ ⟨k+n⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    apply SimpleGraph.Adj.reachable
    exact (adjacent_iff _ _).2 (Or.inl (by dsimp; omega))

private theorem reach (a b : Vertex) : graph.Reachable a b := by
  wlog h : a.coord ≤ b.coord generalizing a b
  · exact (this b a (by omega)).symm
  have eq : (⟨a.coord+(b.coord-a.coord).toNat⟩ : Vertex) = b := by ext; dsimp; omega
  exact eq ▸ steps a.coord (b.coord-a.coord).toNat

/-- Every walk from one side of the cut to the other uses its unique crossing edge. -/
private theorem crosses (k : ℤ) {a b : Vertex} (p : graph.Walk a b) (ha : a.coord ≤ k) (hb : k < b.coord) :
    s((⟨k⟩ : Vertex), (⟨k+1⟩ : Vertex)) ∈ p.edges := by
  induction p with
  | nil => omega
  | @cons a v b edge rest ih =>
    have h := (adjacent_iff a v).1 edge
    by_cases hv : v.coord ≤ k
    · exact List.mem_cons_of_mem _ (ih hv hb)
    · have ea : a = ⟨k⟩ := by ext; dsimp; omega
      have ev : v = ⟨k+1⟩ := by ext; dsimp; omega
      apply List.mem_cons.mpr ∘ Or.inl
      change s((⟨k⟩ : Vertex), (⟨k+1⟩ : Vertex)) = s(a,v)
      rw [ea, ev]

theorem integerLine_isTree : IsOrientedTree Vertex := by
  refine ⟨?_, ?_, ?_, ⟨⟨reach⟩, ?_⟩⟩
  · intro a e
    have := e.down.2
    omega
  · intro a b e f
    exact @Subsingleton.elim (PLift (a.coord % 2 = 0 ∧ (b.coord = a.coord+1 ∨ a.coord = b.coord+1))) _ e f
  · intro a b e f
    obtain ⟨ha, h⟩ := e.down
    have hb := f.down.1
    omega
  · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    intro a b hab
    have up (v w : Vertex) (hw : w.coord = v.coord+1) : graph.IsBridge s(v,w) := by
      apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
      intro p
      have eq : (⟨v.coord+1⟩ : Vertex) = w := by ext; exact hw.symm
      exact eq ▸ crosses v.coord p le_rfl (by omega)
    rcases (adjacent_iff a b).1 hab with h | h
    · exact up a b h
    · rw [Sym2.eq_swap]
      exact up b a h

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex
