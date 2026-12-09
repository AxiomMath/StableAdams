module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMap
import Mathlib.CategoryTheory.Monoidal.Mon
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre map of an isomorphism over an isomorphism

`isIso_fibMap_of_isIso`: for a map `u : X ⟶ X'` over a base map `b : B ⟶ B'`, if `u` and `b` are
isomorphisms, then the fibre map `fibMap` over an arbitrary base map `φ : A' ⟶ B` is an
isomorphism. This includes every simplex `Δ[m] ⟶ B`, hence the fibres over non-vertex points.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Generic

variable {X X' B B' A' : SSet.{0}} (π : X ⟶ B) (π' : X' ⟶ B') (u : X ⟶ X') (b : B ⟶ B') (hu : u ≫ π' = π ≫ b)
  (φ : A' ⟶ B)

/-- **Generic**: the fibre map of an isomorphism over an isomorphism is an isomorphism. -/
theorem isIso_fibMap_of_isIso [IsIso u] [IsIso b] : IsIso (fibMap π π' u b hu φ) := by
  have h1 : inv u ≫ π = π' ≫ inv b := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hu, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨⟨pullback.lift (pullback.fst _ _ ≫ inv u) (pullback.snd _ _) ?_, ?_, ?_⟩⟩
  · rw [Category.assoc, h1, ← Category.assoc, pullback.condition]
    simp
  · apply pullback.hom_ext <;> simp [fibMap]
  · apply pullback.hom_ext <;> simp [fibMap]

end Generic

variable {n : ℕ} (I : Fin n → ℕ) {A' : SSet.{0}}

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
