/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

/-!
# The presheaf of continuous ℤ-valued functions

For a space `X`, `contZPresheaf X : U ↦ C(U, ℤ)` (`ℤ` discrete) is the presheaf of abelian groups
with restriction by precomposition.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (X : TopCat.{0})

/-- `U ↦ C(U, ℤ)`. -/
def contZPresheaf : TopCat.Presheaf AddCommGrpCat.{0} X where
  obj U := AddCommGrpCat.of C((unop U : Opens X), ℤ)
  map {U V} i := AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom'
    ⟨fun x => ⟨x.1, i.unop.le x.2⟩, continuous_subtype_val.subtype_mk _⟩)
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
