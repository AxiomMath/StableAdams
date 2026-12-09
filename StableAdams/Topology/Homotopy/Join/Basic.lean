module

public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# The topological join

`TopologicalJoin X Y` is the quotient of `X × I × Y` which forgets the `Y`
coordinate at time zero and the `X` coordinate at time one.  The quotient
inherits Mathlib's quotient topology.  The sphere identification is developed
below the basic quotient interface.
-/

universe u v w

namespace TopologicalJoin

/-- The generating equivalence relation for the join.  At time zero only the
`X` coordinate remains, and at time one only the `Y` coordinate remains. -/
def Rel (X : Type u) (Y : Type v)
    (a b : (X × unitInterval) × Y) : Prop :=
  a.1.2 = b.1.2 ∧
    (a.1.2 = 1 ∨ a.1.1 = b.1.1) ∧
    (a.1.2 = 0 ∨ a.2 = b.2)

end TopologicalJoin

/-- The topological join, with the quotient topology from `X × I × Y`. -/
def TopologicalJoin (X : Type u) (Y : Type v) : Type (max u v) :=
  Quot (TopologicalJoin.Rel X Y)

instance {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (TopologicalJoin X Y) :=
  inferInstanceAs (TopologicalSpace (Quot (TopologicalJoin.Rel X Y)))

namespace TopologicalJoin

variable {X : Type u} {Y : Type v}

/-- A point of the join represented by a point of each space and a time. -/
def mk (x : X) (t : unitInterval) (y : Y) : TopologicalJoin X Y :=
  Quot.mk (Rel X Y) ((x, t), y)

@[simp] theorem mk_zero (x : X) (y y' : Y) :
    mk x 0 y = mk x 0 y' :=
  Quot.sound ⟨rfl, Or.inr rfl, Or.inl rfl⟩

@[simp] theorem mk_one (x x' : X) (y : Y) :
    mk x 1 y = mk x' 1 y :=
  Quot.sound ⟨rfl, Or.inl rfl, Or.inr rfl⟩

/-- Every join point has a representative. -/
theorem exists_rep (z : TopologicalJoin X Y) :
    ∃ x : X, ∃ t : unitInterval, ∃ y : Y, z = mk x t y := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨⟨x, t⟩, y⟩
    exact ⟨x, t, y, rfl⟩

/-- The quotient universal map. -/
def lift {Z : Type w} (f : (X × unitInterval) × Y → Z)
    (h : ∀ a b, Rel X Y a b → f a = f b) : TopologicalJoin X Y → Z :=
  Quot.lift f h

@[simp] theorem lift_mk {Z : Type w} (f : (X × unitInterval) × Y → Z)
    (h : ∀ a b, Rel X Y a b → f a = f b) (x : X) (t : unitInterval) (y : Y) :
    lift f h (mk x t y) = f ((x, t), y) := rfl

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map on the cylinder which respects endpoint collapse descends
continuously to the join. -/
theorem continuous_lift {Z : Type w} [TopologicalSpace Z]
    (f : (X × unitInterval) × Y → Z)
    (h : ∀ a b, Rel X Y a b → f a = f b)
    (hf : Continuous f) : Continuous (lift f h) :=
  continuous_quot_lift h hf

/-- A join of compact spaces is compact. -/
theorem compactSpace [CompactSpace X] [CompactSpace Y] :
    CompactSpace (TopologicalJoin X Y) := by
  change CompactSpace (Quot (Rel X Y))
  infer_instance

end Topology

end TopologicalJoin
