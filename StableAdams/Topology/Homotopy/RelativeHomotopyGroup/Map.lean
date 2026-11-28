/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.RelGenLoop

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy
noncomputable section
namespace StableAdams.CubicalRelativeHomotopy

universe u v w

/-- A continuous map of pairs carrying a chosen basepoint to a chosen basepoint. -/
structure BasedPairMap
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (a : A) (b : B) where
  /-- The underlying continuous map of ambient spaces. -/
  toContinuousMap : C(X, Y)
  /-- The underlying map carries the distinguished subspace into the target subspace. -/
  mapsTo' : Set.MapsTo toContinuousMap A B
  /-- The chosen basepoint is preserved. -/
  map_basepoint' : toContinuousMap a = b

namespace RelGenLoop

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {a : A} {b : B} {c : C} {n : ℕ}

/-- Postcomposition of a relative generalized loop by a based map of pairs. -/
def map (f : BasedPairMap A B a b) (p : RelGenLoop n X A a) : RelGenLoop n Y B b :=
  ⟨f.toContinuousMap.comp p.val,
    fun y hy => f.mapsTo' (p.property.1 y hy),
    fun y hy => by
      rw [ContinuousMap.comp_apply, p.property.2 y hy, f.map_basepoint']⟩

@[simp]
theorem map_apply (f : BasedPairMap A B a b) (p : RelGenLoop n X A a) (y : I^Fin n) :
    (map f p).val y = f.toContinuousMap (p.val y) :=
  rfl

/-- Postcomposition by a based pair map preserves relative homotopy. -/
theorem map_homotopic {p q : RelGenLoop n X A a} (H : RelGenLoop.Homotopic p q)
    (f : BasedPairMap A B a b) :
    RelGenLoop.Homotopic (map f p) (map f q) := by
  obtain ⟨H⟩ := H
  refine ⟨⟨⟨fun sy => f.toContinuousMap (H (sy.1, sy.2)),
      f.toContinuousMap.continuous.comp H.continuous⟩, ?_, ?_⟩, ?_⟩
  · intro y
    exact congrArg f.toContinuousMap (H.map_zero_left y)
  · intro y
    exact congrArg f.toContinuousMap (H.map_one_left y)
  · intro s
    constructor
    · intro y hy
      exact f.mapsTo' ((H.prop s).1 y hy)
    · intro y hy
      change f.toContinuousMap ((H.curry s) y) = (b : Y)
      rw [(H.prop s).2 y hy, f.map_basepoint']

end RelGenLoop

namespace RelHomotopyGroup

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {a : A} {b : B} {c : C} {n : ℕ}

/-- The map on relative homotopy classes induced by a based map of pairs. -/
def map (f : BasedPairMap A B a b) : π_rel n X A a → π_rel n Y B b :=
  Quotient.map (RelGenLoop.map f) fun _ _ H => RelGenLoop.map_homotopic H f

@[simp]
theorem map_mk (f : BasedPairMap A B a b) (p : RelGenLoop n X A a) :
    map f (⟦p⟧ : π_rel n X A a) = ⟦RelGenLoop.map f p⟧ :=
  rfl

end RelHomotopyGroup
end StableAdams.CubicalRelativeHomotopy
