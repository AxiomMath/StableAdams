module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.H0Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The virtual rank `T → ℤ` on integral homology (rank to `HZ`)

* `vrankC : C(T, ℤ)`, the actual virtual-rank map; `pi0Z : ZerothHomotopy ℤ ≃ ℤ`;
* **`isIso_hZ_vrank_zero`**: `H₀(vrank) : H₀(Sing T; ℤ) → H₀(Sing ℤ; ℤ)` is an isomorphism (both are `ℤ[ℤ]`, through
  `h0T` and `homology₀Iso`, and the map is the identity of `ℤ` on components).
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The virtual rank as a continuous map. -/
def vrankC : C(Tel, ℤ) := ⟨vrank, continuous_vrank⟩

theorem eq_of_joined_int {m n : ℤ} (h : Joined m n) : m = n := by
  obtain ⟨γ⟩ := h
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simpa only [Path.source, Path.target] using this

/-- `π₀(ℤ) ≃ ℤ`. -/
def pi0Z : ZerothHomotopy ℤ ≃ ℤ where
  toFun := Quotient.lift id fun _ _ h => eq_of_joined_int h
  invFun := ZerothHomotopy.mk
  left_inv c := by induction c using Quotient.inductionOn; rfl
  right_inv _ := rfl

theorem h0_vrank : hZ 0 vrankC ≫ (h0Iso pi0Z).hom = h0T.hom := by
  rw [h0T_eq, h0_nat pi0T pi0Z vrankC id (fun _ => rfl), Sigma.map'_id_id, Category.comp_id]

/-- **`H₀(vrank)` is an isomorphism.** -/
instance isIso_hZ_vrank_zero : IsIso (hZ 0 vrankC) := by
  have e : hZ 0 vrankC = h0T.hom ≫ (h0Iso pi0Z).inv := by
    rw [← h0_vrank, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

end StableAdams.ConnectiveComplexKTheory.KGeom
