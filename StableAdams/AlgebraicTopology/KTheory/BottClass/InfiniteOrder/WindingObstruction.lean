module

public import StableAdams.Topology.Sphere.Hemisphere.HopfCoordinates
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Circle.WindingObstructionDegree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive winding on the actual Hopf model of the two-sphere

A nonzero continuous scalar on punctured complex two-space cannot have
positive integral weight under the Hopf scalar action.  This is the form
needed for determinants produced by stable Bott projection equivalences.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

noncomputable section

/-- The exact punctured Hopf-coordinate scalar action has no continuous
nowhere-zero scalar of positive integer degree. -/
theorem not_nonvanishing_hopfScale_degree
    (k : ℕ) (hk : 0 < k)
    (g : PuncturedComplexTwo → ℂ)
    (hcont : Continuous g)
    (hne : ∀ u, g u ≠ 0)
    (hscale : ∀ (c : ℂ) (hc : c ≠ 0) (u : PuncturedComplexTwo),
      g (hopfScale c hc u) = c ^ k * g u) : False := by
  let f : (Fin 2 → ℂ) → ℂ := fun z =>
    if hz : z ≠ 0 then (g ⟨z, hz⟩)⁻¹ else 0
  have hfcont : ContinuousOn f (BottWinding.punctured 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (fun u : PuncturedComplexTwo => f u.1) =
        (fun u : PuncturedComplexTwo => (g u)⁻¹) := by
      funext u
      simp [f, u.2]
    change Continuous (fun u : PuncturedComplexTwo => f u.1)
    rw [heq]
    exact hcont.fun_inv₀ hne
  have hfhom : ∀ (c : ℂ) (z : Fin 2 → ℂ), c ≠ 0 → z ≠ 0 →
      f (c • z) = (c ^ k)⁻¹ * f z := by
    intro c z hc hz
    have hcz : c • z ≠ 0 := smul_ne_zero hc hz
    simp only [f, dite_eq_left hcz, dite_eq_left hz]
    rw [show (⟨c • z, hcz⟩ : PuncturedComplexTwo) =
      hopfScale c hc ⟨z, hz⟩ from rfl, hscale]
    simp [mul_inv_rev, mul_comm]
  have hfne : ∀ z : Fin 2 → ℂ, z ≠ 0 → f z ≠ 0 := by
    intro z hz
    simp [f, hz, hne ⟨z, hz⟩]
  exact BottWinding.not_nonvanishing_homogeneous_degree (N := 1)
    (by omega) k hk f hfcont hfhom hfne

end

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
