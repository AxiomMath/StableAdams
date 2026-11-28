module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.SingularPieces
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fat-wedge pieces are the fibres of the smaller rigid blocks

For a block `A` of the actual rigid bundle and `T : Finset (Fin n)`, the piece
`F_T = {x ∈ ∏_t V_t | x_t = basepoint for t ∈ T}` (`PieceT`) is the actual fibre of the rigid
sub-bundle `E_{A \ T}`:

* `mem_sphSet_of`: membership criterion in a factor set;
* **`pieceHomeo`**: `F_T ≃ₜ FibX n I (A \ T)`, coordinatewise the identity on values;
* `fatPiece_eq_pieceT`: the fat-wedge piece `fatPiece I A t` is the single piece `F_{{t}}`.
-/

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ)

/-- Membership in a factor set: either the factor is full, or the point is the basepoint. -/
theorem mem_sphSet_of {i : ℕ} {b : Bool} {y : SphT i} (h : b = true ∨ y = sphBase i) : y ∈ sphSet i b := by
  rcases h with h | h
  · subst h; exact Set.mem_univ _
  · subst h; exact sphBase_mem _ _

variable (A T : Finset (Fin n))

/-- The piece `F_T ⊆ ∏_t V_t`. -/
abbrev PieceT : Set (FibX n I A) := Set.ofPred fun x => ∀ t ∈ T, (x t).1 = sphBase (I t)

/-- **The piece `F_T` is the fibre of `E_{A \ T}`.** -/
def pieceHomeo : PieceT I A T ≃ₜ FibX n I (A \ T) where
  toFun x := fun t => ⟨(x.1 t).1, mem_sphSet_of (by
    by_cases hA : t ∈ A
    · by_cases hT : t ∈ T
      · exact Or.inr (x.2 t hT)
      · exact Or.inl (decide_eq_true (Finset.mem_sdiff.2 ⟨hA, hT⟩))
    · exact Or.inr (val_eq_base_of_not_mem I hA _))⟩
  invFun y := ⟨fun t => ⟨(y t).1, mem_sphSet_of (by
      by_cases hA : t ∈ A
      · exact Or.inl (decide_eq_true hA)
      · exact Or.inr (val_eq_base_of_not_mem I (fun h => hA (Finset.mem_sdiff.1 h).1) _))⟩,
    fun t hT => val_eq_base_of_not_mem I (fun h => (Finset.mem_sdiff.1 h).2 hT) _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun t =>
    (continuous_subtype_val.comp ((continuous_apply t).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi fun t =>
    (continuous_subtype_val.comp (continuous_apply t)).subtype_mk _).subtype_mk _

theorem fatPiece_eq_pieceT (t : Fin n) : fatPiece I A t = PieceT I A {t} := by
  ext x
  constructor
  · intro hx u hu
    rw [Finset.mem_singleton.1 hu]
    exact hx
  · intro hx
    exact hx t (Finset.mem_singleton_self t)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
