module

public import StableAdams.Topology.Homotopy.Join.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The topological suspension

`Suspension X` is the quotient of `I × X` that collapses each endpoint
slice to a point.  The sphere identification is developed below the basic
quotient interface.
-/

universe u v

namespace Suspension

/-- The generating equivalence relation for the suspension.  Each endpoint
slice is collapsed separately. -/
def Rel (X : Type u) (a b : unitInterval × X) : Prop :=
  a.1 = b.1 ∧ (a.1 = 0 ∨ a.1 = 1 ∨ a.2 = b.2)

end Suspension

/-- The unreduced suspension of a topological space. -/
def Suspension (X : Type u) : Type u := Quot (Suspension.Rel X)

instance {X : Type u} [TopologicalSpace X] : TopologicalSpace (Suspension X) :=
  inferInstanceAs (TopologicalSpace (Quot (Suspension.Rel X)))

namespace Suspension

variable {X : Type u}

/-- A suspension point represented by a time and a point of the base. -/
def mk (t : unitInterval) (x : X) : Suspension X :=
  Quot.mk (Rel X) (t, x)

@[simp] theorem mk_zero (x y : X) : mk 0 x = mk 0 y :=
  Quot.sound ⟨rfl, Or.inl rfl⟩

@[simp] theorem mk_one (x y : X) : mk 1 x = mk 1 y :=
  Quot.sound ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- Every suspension point has a representative. -/
theorem exists_rep (z : Suspension X) : ∃ t : unitInterval, ∃ x : X, z = mk t x := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with ⟨t, x⟩
    exact ⟨t, x, rfl⟩

/-- The quotient universal map. -/
def lift {Y : Type v} (f : unitInterval × X → Y)
    (h : ∀ a b, Rel X a b → f a = f b) : Suspension X → Y :=
  Quot.lift f h

@[simp] theorem lift_mk {Y : Type v} (f : unitInterval × X → Y)
    (h : ∀ a b, Rel X a b → f a = f b) (t : unitInterval) (x : X) :
    lift f h (mk t x) = f (t, x) := rfl

section Topology

variable [TopologicalSpace X]

/-- The quotient injection from the cylinder is continuous. -/
theorem continuous_mk : Continuous (fun a : unitInterval × X => mk a.1 a.2) :=
  continuous_quot_mk

/-- A continuous map constant on each endpoint slice descends continuously
from the cylinder to the suspension. -/
theorem continuous_lift {Y : Type v} [TopologicalSpace Y]
    (f : unitInterval × X → Y)
    (h : ∀ a b, Rel X a b → f a = f b)
    (hf : Continuous f) : Continuous (lift f h) :=
  continuous_quot_lift h hf

/-- The suspension of a compact space is compact. -/
theorem compactSpace [CompactSpace X] : CompactSpace (Suspension X) := by
  change CompactSpace (Quot (Rel X))
  infer_instance

end Topology

end Suspension

namespace TopologicalJoin

variable {X : Type u} {Y : Type v} {Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The quotient part of the Hopf construction: a continuous multiplication
`X × Y → Z` induces a continuous map `X ⋆ Y → Suspension Z`. -/
noncomputable def toSuspension (f : ContinuousMap (X × Y) Z) :
    ContinuousMap (TopologicalJoin X Y) (Suspension Z) := by
  let g : (X × unitInterval) × Y → Suspension Z :=
    fun a => Suspension.mk a.1.2 (f (a.1.1, a.2))
  have hg : ∀ a b, Rel X Y a b → g a = g b := by
    intro a b hab
    obtain ⟨ht, hx, hy⟩ := hab
    apply Quot.sound
    refine ⟨ht, ?_⟩
    rcases hy with h0 | hy
    · exact Or.inl h0
    rcases hx with h1 | hx
    · exact Or.inr (Or.inl h1)
    · have hp : (a.1.1, a.2) = (b.1.1, b.2) := Prod.ext hx hy
      exact Or.inr (Or.inr (congrArg f hp))
  have hgc : Continuous g := by
    change Continuous ((fun p : unitInterval × Z => Suspension.mk p.1 p.2) ∘
      (fun a : (X × unitInterval) × Y => (a.1.2, f (a.1.1, a.2))))
    exact Suspension.continuous_mk.comp (by fun_prop)
  exact ⟨lift g hg, continuous_lift g hg hgc⟩

@[simp] theorem toSuspension_mk (f : ContinuousMap (X × Y) Z)
    (x : X) (t : unitInterval) (y : Y) :
    toSuspension f (mk x t y) = Suspension.mk t (f (x, y)) := rfl

end TopologicalJoin
