/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Data.Nat.Notation
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cubes of dimension `a + 1 + b` have a coordinate

The instance `nonempty_fin_succ_add : Nonempty (Fin (a + 1 + b))`.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Cubes of dimension `a + 1 + b` have a coordinate. -/
instance nonempty_fin_succ_add (a b : ℕ) : Nonempty (Fin (a + 1 + b)) := ⟨⟨0, by omega⟩⟩

end StableAdams.PLocalPicardGroup.LocalSphere
