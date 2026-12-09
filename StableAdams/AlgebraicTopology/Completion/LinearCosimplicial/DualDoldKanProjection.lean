module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The dual Dold–Kan projection kills the positive cofaces

For a cosimplicial simplicial set `Z` with a linear structure `L` (linear codegeneracies and
positive cofaces), the projection `π = (1 - d^{m+1} s^m) ⋯ (1 - d^1 s^0) : M^{m+1} ⟶ N^{m+1}`
(`normProj`) vanishes on the image of every positive coface `d^i`, `1 ≤ i ≤ m + 1`
(`normProj_dL`). This is the identity that makes `π ∘ z_{s+1}` vanish on the faces `1, …, s+1` of
`Δ[s+1]` for a family `z` in `Tot_{s+1} Z` — the first ingredient of the linear fibre square of the
stage `Tot_{s+1} Z ⟶ Tot_s Z`.

* `dL_dL`: `d^{j+1} d^i = d^i d^j` for `1 ≤ i ≤ j` (linear cofaces);
* `projAux_dL`: after `r` steps, `d^i y` is killed for `i ≤ r` and commutes with the projection one
  level down for `i > r`.
-/

open CategoryTheory Simplicial

universe u v

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Reedy

variable {R : Type v} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)

/-- `d^{j+1} d^i = d^i d^j` for `1 ≤ i ≤ j`. -/
lemma dL_dL (n i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hj : j < n + 2) (p : SimplexCategoryᵒᵖ)
    (y : (L.M n).obj p) :
    L.dL (n + 1) (j + 1) (by omega) (by omega) p (L.dL n i (by omega) hi p y) =
      L.dL (n + 1) i (by omega) hi p (L.dL n j hj (by omega) p y) := by
  apply L.E_injective
  rw [L.E_dL, L.E_dL, L.E_dL, L.E_dL]
  change (Z.δ ⟨i, by omega⟩ ≫ Z.δ (Fin.succ ⟨j, hj⟩)).app p _ =
    (Z.δ ⟨j, hj⟩ ≫ Z.δ (Fin.castSucc ⟨i, by omega⟩)).app p _
  rw [CosimplicialObject.δ_comp_δ (X := Z) (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩)
    (by simp [Fin.le_def]; omega)]

/-- **The partial projections on positive cofaces.** For `y ∈ M^{k+1}` and `1 ≤ i ≤ k + 2`:
after `r` steps, `d^i y` is killed if `i ≤ r`, and `P_r (d^i y) = d^i (P_r y)` if `r < i`. -/
theorem projAux_dL (k : ℕ) (p : SimplexCategoryᵒᵖ) :
    ∀ r, r ≤ k + 2 → ∀ (i : ℕ) (hi0 : 0 < i) (hi : i < k + 3) (y : (L.M (k + 1)).obj p),
      (i ≤ r → projAux L (k + 1) p r (L.dL (k + 1) i hi hi0 p y) = 0) ∧
      (r < i → projAux L (k + 1) p r (L.dL (k + 1) i hi hi0 p y) =
        L.dL (k + 1) i hi hi0 p (projAux L k p r y)) := by
  intro r
  induction r with
  | zero =>
    intro _ i hi0 hi y
    exact ⟨fun h => absurd h (by omega), fun _ => rfl⟩
  | succ r ih =>
    intro hr i hi0 hi y
    have hstep := fun x => projAux_succ L (k + 1) p r (by omega) x
    refine ⟨fun hir => ?_, fun hri => ?_⟩
    · rw [hstep]
      rcases Nat.lt_or_ge i (r + 1) with hlt | hge
      · rw [(ih (by omega) i hi0 hi y).1 (by omega), map_zero, map_zero, sub_zero]
      · obtain rfl : i = r + 1 := by omega
        rw [(ih (by omega) (r + 1) hi0 hi y).2 (by omega), L.sL_dL_self (k + 1) r (by omega),
          sub_self]
    · rw [hstep, (ih (by omega) i hi0 hi y).2 (by omega)]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [L.sL_dL_lt k r i' (by omega) (by omega),
        ← dL_dL L k (r + 1) i' (by omega) (by omega) (by omega),
        projAux_succ L k p r (by omega), map_sub]

/-- **The projection kills the positive cofaces**: `π (d^i y) = 0` for `1 ≤ i ≤ k + 2`. -/
theorem normProj_dL (k : ℕ) (p : SimplexCategoryᵒᵖ) (i : ℕ) (hi0 : 0 < i) (hi : i < k + 3)
    (y : (L.M (k + 1)).obj p) :
    ((normProj L (k + 1)).app p).hom (L.dL (k + 1) i hi hi0 p y) = 0 := by
  apply Subtype.ext
  exact (projAux_dL L k p (k + 2) le_rfl i hi0 hi y).1 (by omega)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
