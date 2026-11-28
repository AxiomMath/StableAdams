module

public import Mathlib.Basic.Complex.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Serre fibrations split along clopen pieces

* **`serre_of_clopen`**: a map that is a Serre fibration on each piece of a clopen partition of its total space is
  a Serre fibration (cubes are connected).
-/

noncomputable section

open CategoryTheory MvPolynomial Topology StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}

/-- **Serre fibrations glue along clopen partitions of the total space.** -/
theorem serre_of_clopen {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) (E₁ : Set E)
    (hE₁ : IsClopen E₁)
    (h₁ : IsSerreFibration (p.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(E₁, B)))
    (h₂ : IsSerreFibration (p.comp ⟨Subtype.val, continuous_subtype_val⟩ : C((E₁ᶜ : Set E), B))) :
    IsSerreFibration p := by
  intro m g H hH
  have hcl : IsClopen (g ⁻¹' E₁) := hE₁.preimage g.continuous
  rcases isClopen_iff.1 hcl with h0 | h1
  · -- the cube lands in the complement
    have hg : ∀ x, g x ∈ E₁ᶜ := fun x hx => by
      have : x ∈ g ⁻¹' E₁ := hx
      rw [h0] at this; exact this
    let g' : C(Cube m, (E₁ᶜ : Set E)) := ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩
    obtain ⟨L, hL0, hL⟩ := h₂ m g' H fun x => hH x
    refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C((E₁ᶜ : Set E), E)).comp L, fun x => ?_, ?_⟩
    · show (L (x, 0)).1 = g x
      rw [hL0]; rfl
    · ext y
      exact congrArg (fun f : C(Cube m × unitInterval, B) => f y) hL
  · have hg : ∀ x, g x ∈ E₁ := fun x => by
      have : x ∈ g ⁻¹' E₁ := by rw [h1]; trivial
      exact this
    let g' : C(Cube m, E₁) := ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩
    obtain ⟨L, hL0, hL⟩ := h₁ m g' H fun x => hH x
    refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(E₁, E)).comp L, fun x => ?_, ?_⟩
    · show (L (x, 0)).1 = g x
      rw [hL0]; rfl
    · ext y
      exact congrArg (fun f : C(Cube m × unitInterval, B) => f y) hL

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
