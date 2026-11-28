module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.Shrink
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

set_option backward.privateInPublic true

/-!
# The genuine Puppe homotopy equivalence

The outer-height raise followed by the inner-height shrink deforms the
identity of `Cone (collapse f)` to the comparison's section-composite.
Together with the strict identity on `Suspension Y`, this gives an actual
homotopy equivalence for the literal quotient mapping-cone model.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem maxTime_comm (s t : unitInterval) :
    maxTime s t = maxTime t s := by
  apply Subtype.ext
  exact max_comm _ _

private theorem shrinkBottom_one (f : C(X, Y)) [Nonempty X]
    (z : Suspension X) :
    shrinkBottom f (1, z) = fromSuspension f (Suspension.map f z) := by
  rcases Suspension.exists_rep z with ⟨u, x, rfl⟩
  rw [shrinkBottom_mk, shrinkTime_one,
      ← base_eq_cylinder_zero f x,
      Suspension.map_mk, fromSuspension_mk]

private theorem shrinkInner_one (f : C(X, Y)) [Nonempty X]
    (v : unitInterval) (z : Space f) :
    shrinkInner f ((1, v), z) = fromSuspension f (contraction f (z, v)) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · change shrinkInner f ((1, v), base f y) =
        fromSuspension f (contraction f (base f y, v))
      rw [shrinkInner_base, contraction_base, fromSuspension_mk]
    · rcases q with ⟨x, u⟩ | q
      · change shrinkInner f ((1, v), cylinder f (x, u)) =
          fromSuspension f (contraction f (cylinder f (x, u), v))
        rw [shrinkInner_cylinder, contraction_cylinder, fromSuspension_mk,
            shrinkTime_one, ← base_eq_cylinder_zero f x,
            maxTime_comm]
      · cases q
        change shrinkInner f ((1, v), apex f) =
          fromSuspension f (contraction f (apex f, v))
        rw [shrinkInner_apex, contraction_apex, fromSuspension_mk,
            cylinder_one_eq_apex]

/-- The terminal inner shrink is the comparison's reverse composite. -/
theorem shrinkValue_one (f : C(X, Y)) [Nonempty X]
    (z : Space (collapse f)) :
    shrinkValue f (1, z) = fromSuspension f (toSuspension f z) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with q | r
    · change shrinkValue f (1, base (collapse f) q) =
        fromSuspension f (toSuspension f (base (collapse f) q))
      rw [shrinkValue_base, toSuspension_base, shrinkBottom_one]
    · rcases r with ⟨c, v⟩ | r
      · change shrinkValue f (1, cylinder (collapse f) (c, v)) =
          fromSuspension f (toSuspension f (cylinder (collapse f) (c, v)))
        rw [shrinkValue_cylinder, toSuspension_cylinder, shrinkInner_one]
      · cases r
        change shrinkValue f (1, apex (collapse f)) =
          fromSuspension f (toSuspension f (apex (collapse f)))
        rw [shrinkValue_apex]
        change apex (collapse f) =
          fromSuspension f (Suspension.mk 1 (f (Classical.choice ‹Nonempty X›)))
        rw [fromSuspension_mk, cylinder_one_eq_apex]

/-- The end map of the outer-height normalization. -/
def raisedMap (f : C(X, Y)) [Nonempty X] :
    C(Space (collapse f), Space (collapse f)) :=
  ⟨fun z => raiseValue f (1, z),
    (raiseValue f).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The first stage is a homotopy from the identity to `raisedMap`. -/
def raiseHomotopy (f : C(X, Y)) [Nonempty X] :
    ContinuousMap.Homotopy (ContinuousMap.id _) (raisedMap f) where
  toContinuousMap := raiseValue f
  map_zero_left := raiseValue_zero f
  map_one_left := by intro z; rfl

/-- The second stage joins `raisedMap` to the section-comparison composite. -/
def shrinkHomotopy (f : C(X, Y)) [Nonempty X] :
    ContinuousMap.Homotopy (raisedMap f)
      ((fromSuspension f).comp (toSuspension f)) where
  toContinuousMap := shrinkValue f
  map_zero_left := shrinkValue_zero_eq_raiseValue_one f
  map_one_left := shrinkValue_one f

/-- The identity of the iterated cone is homotopic to the reverse
comparison composite. -/
def comparisonCompositeHomotopy (f : C(X, Y)) [Nonempty X] :
    ContinuousMap.Homotopy (ContinuousMap.id _)
      ((fromSuspension f).comp (toSuspension f)) :=
  (raiseHomotopy f).trans (shrinkHomotopy f)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
