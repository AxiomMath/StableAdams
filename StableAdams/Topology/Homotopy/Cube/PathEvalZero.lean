module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of https://github.com/Vilin97/lean-pool.
-/

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead

/-!
# Evaluation of paths at `0`

`PathSpace.eval₀ Y : C(I, Y) ⟶ Y` evaluates a path at its source, and `prodMap_id_id` says that
the product of two identity maps is the identity.
-/

universe u
-- import Mathlib.Topology.Category.TopCat.Limits.Basic

open scoped Topology _root_.Topology unitInterval _root_.unitInterval CategoryTheory _root_.CategoryTheory

namespace ContinuousMap
open _root_.ContinuousMap

lemma prodMap_id_id (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    ContinuousMap.prodMap (ContinuousMap.id X) (ContinuousMap.id Y) = ContinuousMap.id _ :=
  rfl

end ContinuousMap

namespace TopCat
open _root_.TopCat

-- /-- The cylinder whose base is `A` -/
-- abbrev Cyl (A : TopCat.{u}) : TopCat.{u} := TopCat.of (A × I)

-- /-- The space of paths in `Y` -/
-- abbrev PathSpace (Y : TopCat.{u}) : TopCat.{u} := TopCat.of C(I, Y)

namespace PathSpace

/-- Given a path, return its source point (value at 0).
The continuity of this function, through typeclass resolution,
implicitly relies on the fact that `I` is locally compact. -/
abbrev eval₀ (Y : TopCat.{u}) : TopCat.of C(I, Y) ⟶ Y :=
  ofHom
    { toFun f := f 0
      continuous_toFun := Continuous.eval continuous_id continuous_const }

end PathSpace

end TopCat

end StableAdams.GammaSpaceHomotopyTheory.Whitehead
