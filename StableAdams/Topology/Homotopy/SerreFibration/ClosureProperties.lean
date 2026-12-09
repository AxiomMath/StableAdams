module

public import StableAdams.Topology.Homotopy.SerreFibration.Basic
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closure properties of cube-tested Serre fibrations

Composition, retracts in the arrow category, and product projections.
Ownership: gamma-spectra helper, namespace `StableAdams.GammaSpaceHomotopyTheory.Serre`.
-/

open scoped unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

variable {E B C : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]

/-- Serre fibrations are closed under composition. -/
theorem IsSerre.comp {q₁ : C(E, B)} {q₂ : C(B, C)} (h₁ : IsSerre q₁) (h₂ : IsSerre q₂) :
    IsSerre (q₂.comp q₁) := by
  intro m g H _ hH0
  obtain ⟨L₂, hL₂0, hL₂⟩ := h₂ m (q₁.comp g) H (Set.subset_univ _) hH0
  obtain ⟨L, hL0, hL⟩ := h₁ m g L₂ (Set.subset_univ _) fun x => by
    rw [hL₂0]; rfl
  refine ⟨L, hL0, ?_⟩
  rw [ContinuousMap.comp_assoc, hL, hL₂]

/-- Serre fibrations are closed under retracts in the arrow category: if `q` is a retract of `q'`
via `(i, j) : q → q'` and `(r, s) : q' → q` with `r ∘ i = id`, `s ∘ j = id`, then `q'` Serre
implies `q` Serre. -/
theorem IsSerre.of_retract {E' B' : Type*} [TopologicalSpace E'] [TopologicalSpace B']
    {q : C(E, B)} {q' : C(E', B')} (i : C(E, E')) (r : C(E', E)) (j : C(B, B')) (s : C(B', B))
    (hri : ∀ e, r (i e) = e) (hsj : ∀ b, s (j b) = b) (hi : ∀ e, q' (i e) = j (q e))
    (hr : ∀ e', q (r e') = s (q' e')) (hq' : IsSerre q') : IsSerre q := by
  intro m g H _ hH0
  obtain ⟨L', hL'0, hL'⟩ := hq' m (i.comp g) (j.comp H) (Set.subset_univ _) fun x => by
    simp [hH0, hi]
  refine ⟨r.comp L', fun x => by simp [hL'0, hri], ?_⟩
  ext p
  have := congrArg (fun F : C(Cube m × I, B') => F p) hL'
  simp only [ContinuousMap.comp_apply] at this ⊢
  rw [hr, this, hsj]

end StableAdams.GammaSpaceHomotopyTheory.Serre
