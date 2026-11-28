module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.SingularPieces
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The topological fat wedge of the actual fibre

For a block `A` of the actual rigid bundle:

* `fatWedge = ⋃_{t ∈ PosIdx} F_t ⊆ ∏_t V_t` (the positive-rank fat wedge, with pieces `F_t`);
* **`fatWedge_eq_preimage`**: it is exactly the preimage of `∞` under the actual fibre smash;
* `FWRel`: the collapse relation (equal, or both in the fat wedge); **`ker_fibreSmash`**: it is the kernel of the
  smash.
-/

open Topology OnePoint StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The positive-rank fat wedge `⋃_{t ∈ PosIdx} F_t`. -/
def fatWedge : Set (FibX n I A) := ⋃ t : PosIdx I A, fatPiece I A t.1

/-- **The fat wedge is the preimage of `∞` under the smash.** -/
theorem fatWedge_eq_preimage : fatWedge I A = fibreSmash I A ⁻¹' {∞} := by
  ext x
  simp only [fatWedge, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, fibreSmash_eq_infty_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.1, t.2.1, t.2.2, ht⟩
  · rintro ⟨t, hA, hp, hb⟩
    exact ⟨⟨t, hA, hp⟩, hb⟩

/-- The fat-wedge collapse relation: equal, or both in the fat wedge. -/
def FWRel (x y : FibX n I A) : Prop := x = y ∨ (x ∈ fatWedge I A ∧ y ∈ fatWedge I A)

/-- **The kernel of the smash is the fat-wedge collapse.** -/
theorem ker_fibreSmash (x y : FibX n I A) : fibreSmash I A x = fibreSmash I A y ↔ FWRel I A x y := by
  rw [fibreSmash_eq_iff, FWRel, fatWedge_eq_preimage, Set.mem_preimage, Set.mem_preimage,
    Set.mem_singleton_iff, Set.mem_singleton_iff, fibreSmash_eq_infty_iff, fibreSmash_eq_infty_iff]

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
