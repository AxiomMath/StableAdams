module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.NorthPoleCollapse
public import StableAdams.Topology.Homotopy.Suspension.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed cube-boundary quotient model of a positive-dimensional sphere
-/

open Topology Metric
open scoped unitInterval Topology.Homotopy

namespace StableAdams.AlgebraicPermutativeCategories

/-- The relation on `I^d` identifying all points with an endpoint coordinate. -/
def cubeSetoid (d : ℕ) : Setoid (I^ Fin d) where
  r x y := x = y ∨ (x ∈ Cube.boundary (Fin d) ∧ y ∈ Cube.boundary (Fin d))
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
    fun h₁ h₂ => by
      rcases h₁ with rfl | ⟨hx, hy⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩⟩

/-- `I^d / ∂I^d` with its quotient topology. -/
abbrev CubeQuot (d : ℕ) := Quotient (cubeSetoid d)

lemma northPole_eq_sphereNorthPole (n : ℕ) :
    northPole n = (StableAdams.NorthPoleCubeCollapse.sphereNorthPole n : E (n + 1)) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [northPole, StableAdams.NorthPoleCubeCollapse.sphereNorthPole]
  · simp [northPole, StableAdams.NorthPoleCubeCollapse.sphereNorthPole, (Fin.castSucc_lt_last i).ne]

/-- The induced map on the quotient. -/
noncomputable def cubeQuotToSphere (n : ℕ) : CubeQuot (n + 1) → Sph (n + 1) :=
  Quotient.lift (StableAdams.NorthPoleCubeCollapse.northCubeToSphere (n + 1)) fun x y h =>
    (StableAdams.NorthPoleCubeCollapse.northCubeToSphere_eq_iff (n + 1) x y).mpr h

/-- For `d = n + 1 > 0`, the pointed
homeomorphism `q_d : I^d/∂I^d ≃ S^d`, given on representatives by the existing cube-to-sphere
map, sending every boundary class to the last pole `N_d`, with `q_d⁻¹(N_d)` the class of the
zero corner. -/
theorem euclidean_cube_quotient (n : ℕ) :
    ∃ q : CubeQuot (n + 1) ≃ₜ Sph (n + 1),
      (∀ x, q (Quotient.mk _ x) = StableAdams.NorthPoleCubeCollapse.northCubeToSphere (n + 1) x) ∧
      (∀ x ∈ Cube.boundary (Fin (n + 1)), (q (Quotient.mk _ x) : E (n + 2)) = northPole (n + 1)) ∧
      q.symm ⟨northPole (n + 1), by simpa [Sph] using norm_northPole (n + 1)⟩ =
        Quotient.mk _ (fun _ => 0) ∧
      ∀ x y : I^ Fin (n + 1), Quotient.mk (cubeSetoid (n + 1)) x = Quotient.mk _ y ↔
        x = y ∨ (x ∈ Cube.boundary (Fin (n + 1)) ∧ y ∈ Cube.boundary (Fin (n + 1))) := by
  have hcont : Continuous (cubeQuotToSphere n) :=
    continuous_quot_lift _ (StableAdams.NorthPoleCubeCollapse.northCubeToSphere (n + 1)).continuous
  have hinj : Function.Injective (cubeQuotToSphere n) := by
    intro a b h
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact Quotient.sound ((StableAdams.NorthPoleCubeCollapse.northCubeToSphere_eq_iff (n + 1) _ _).mp h)
  have hsurj : Function.Surjective (cubeQuotToSphere n) := by
    intro y
    obtain ⟨x, hx⟩ := StableAdams.NorthPoleCubeCollapse.northCubeToSphere_surjective n y
    exact ⟨Quotient.mk _ x, hx⟩
  let q : CubeQuot (n + 1) ≃ₜ Sph (n + 1) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont
  have hzero : (fun _ => 0 : I^ Fin (n + 1)) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  have hbd : ∀ x ∈ Cube.boundary (Fin (n + 1)),
      (q (Quotient.mk _ x) : E (n + 2)) = northPole (n + 1) := by
    intro x hx
    change (StableAdams.NorthPoleCubeCollapse.northCubeToSphere (n + 1) x : E (n + 2)) = _
    rw [StableAdams.NorthPoleCubeCollapse.northCubeToSphere_boundary _ x hx, northPole_eq_sphereNorthPole]
  refine ⟨q, fun x => rfl, hbd, ?_, fun x y => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩⟩
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext (hbd _ hzero).symm

end StableAdams.AlgebraicPermutativeCategories
