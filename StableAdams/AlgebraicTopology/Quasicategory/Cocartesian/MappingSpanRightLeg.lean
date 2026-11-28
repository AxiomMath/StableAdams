module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The span `M^L ← H(e, z) → M^L`: the right leg

For an inner fibration `p`, deleting vertex `0`, `H(e, z) → L_y`, lifts every boundary: a degree-`n`
test prescribes the face deleting `0` (the given simplex of `L_y`), every face deleting a final-block
vertex (the boundary data) and the fixed prefix `e`, i.e. exactly the inner horn `Λ¹[n + 2]`, over the
fixed base simplex; an inner filler lies in `H(e, z)`.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace Span

universe u

open SSet SSet.stdSimplex

variable {E S : SSet.{u}} (p : E ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ E) (z : E _⦋0⦌)

lemma innerLift [InnerFibration p] {N : ℕ} (i : Fin (N + 3)) (h0 : 0 < i) (hn : i < Fin.last (N + 2))
    (a : (horn.{u} (N + 2) i : SSet.{u}) ⟶ E) (b : (Δ[N + 2] : SSet.{u}) ⟶ S) (h : a ≫ p = (horn (N + 2) i).ι ≫ b) :
    ∃ l : (Δ[N + 2] : SSet.{u}) ⟶ E, (horn (N + 2) i).ι ≫ l = a ∧ l ≫ p = b := by
  have : HasLiftingProperty (horn.{u} (N + 2) i).ι p :=
    (mem_innerFibrations p) _ (horn_ι_mem_innerHornInclusions h0 hn)
  let sq := CommSq.mk h
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Span

end StableAdams.SectionedFibrationClassification
