module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFree
public import Mathlib.LinearAlgebra.TensorProduct.Defs

@[expose] public section

/-!
# The reduced free module on a product of pointed sets

For pointed sets `X, Y`, `L(X × Y) ≅ L(X) × L(Y) × (L(X) ⊗_R L(Y))`,
`e_{(x,y)} ↦ (e_x, e_y, e_x ⊗ e_y)`, naturally in pointed maps and degreewise on pointed
simplicial sets.
-/

open CategoryTheory Finsupp TensorProduct

universe u v

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ReducedFree

variable {R : Type u} [CommRing R]

/-- Linear maps out of `L(X)` agree once they agree on every `e_x`. -/
theorem Lmod_ext {X : Pointed.{u}} {M : Type v} [AddCommGroup M] [Module R M]
    {f g : Lmod R X →ₗ[R] M} (h : ∀ x : X, f (e x) = g (e x)) : f = g := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  exact h x

/-- The product pointed set `(X × Y, (x₀, y₀))`. -/
abbrev prodPointed (X Y : Pointed.{u}) : Pointed.{u} := ⟨X × Y, (X.point, Y.point)⟩

variable (R) in
/-- The target `L(X) × L(Y) × (L(X) ⊗ L(Y))`, the ordinary coordinate product. -/
abbrev Dmod (X Y : Pointed.{u}) : Type u := Lmod R X × Lmod R Y × (Lmod R X ⊗[R] Lmod R Y)

/-! ### Functoriality of the tensor map -/

/-! ### Natural isomorphism and the degreewise version -/

end StableAdams.ArithmeticFractureSquare.ReducedFree

end
