/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Category.TopCat.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BadLocus
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tail projection of a hypersurface

For `δ ∈ ℂ[x₁, …, x_{m'+1}]`, `tailHom δ` is the map `ν = tail : {δ = 0} → ℂ^{m'}` (`tailZ`), which
drops the first coordinate, as a morphism of `TopCat`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology MvPolynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section tail

variable {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)

/-- The map `ν = tail : {δ = 0} → ℂ^{m'}` in `TopCat`. -/
def tailHom : TopCat.of (zeroSet δ) ⟶ TopCat.of (Fin m' → ℂ) :=
  TopCat.ofHom ⟨tailZ δ, continuous_pi fun j => (continuous_apply j.succ).comp continuous_subtype_val⟩

end tail

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
