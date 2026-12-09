/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Basic

@[expose] public section

/-!
# Additivity of direct images of abelian étale sheaves

* `additive_directImage`: direct images of abelian sheaves are additive (they preserve binary
  products, being right adjoints).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

instance additive_directImage : (directImage i AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [IsClosedImmersion i]

end Constructible

end StableAdams.EtaleHomotopyType
