/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Morphisms of the small étale site are determined by their underlying morphisms

* `etale_hom_ext`: two morphisms of `X.Etale` with the same underlying morphism of schemes are
  equal.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {U Y : Scheme.{u}} (j : U ⟶ Y) [Etale j] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ub : Spec (.of Ω) ⟶ U)

lemma etale_hom_ext {X : Scheme.{u}} {A B : X.Etale} {a b : A ⟶ B} (h : a.left = b.left) : a = b :=
  (Scheme.Etale.forget X ⋙ Over.forget X).map_injective h

end Constructible

end StableAdams.EtaleHomotopyType
