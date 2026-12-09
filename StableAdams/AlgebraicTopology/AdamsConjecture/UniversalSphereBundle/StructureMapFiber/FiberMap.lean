module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The map of strict pullbacks induced by a map over a base map

For a map `u : X ⟶ X'` over a base map `b : B ⟶ B'` and any `φ : A ⟶ B` (e.g. a vertex), `fibMap` is
the induced map of strict pullbacks `X ×_B A ⟶ X' ×_{B'} A`.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Generic

variable {X X' B B' A : SSet.{0}} (π : X ⟶ B) (π' : X' ⟶ B') (u : X ⟶ X') (b : B ⟶ B') (hu : u ≫ π' = π ≫ b)
  (φ : A ⟶ B)

/-- The map of strict pullbacks induced by a map over a base map. -/
def fibMap : pullback π φ ⟶ pullback π' (φ ≫ b) :=
  pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
    (by rw [Category.assoc, hu, ← Category.assoc, pullback.condition, Category.assoc])

variable {Y Y' : SSet.{0}} {πX : X ⟶ B} {πY : Y ⟶ B} {πX' : X' ⟶ B'} {πY' : Y' ⟶ B'} {a : X ⟶ Y} {a' : X' ⟶ Y'}
  (ha : a ≫ πY = πX) (ha' : a' ≫ πY' = πX') {u : X ⟶ X'} {v : Y ⟶ Y'} {b : B ⟶ B'}
  (hu : u ≫ πX' = πX ≫ b) (hv : v ≫ πY' = πY ≫ b) (hsq : u ≫ a' = a ≫ v) (φ : A ⟶ B)

end Generic

variable {n : ℕ} (I : Fin n → ℕ) {A' : SSet.{0}}

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
