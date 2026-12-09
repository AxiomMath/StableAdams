module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.RaiseInnerCone

@[expose] public section

/-!
# Shrinking the inner cone after outer-height normalization

The normalized outer height remains `max(v,u)`, while the inner cylinder
height moves from `u` to zero. At `u=1` the outer height is one, so the
formula respects the inner apex quotient.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Parameter `p.1=(s,v)` contains deformation time and outer height;
`p.2` is a point of the first cone. -/
def shrinkInner (f : C(X, Y)) [Nonempty X] :
    C((unitInterval × unitInterval) × Space f, Space (collapse f)) := by
  let g : C((unitInterval × unitInterval) × Y, Space (collapse f)) :=
    ⟨fun p => cylinder (collapse f) (base f p.2, p.1.2),
      (cylinder (collapse f)).continuous.comp
        (((base f).continuous.comp continuous_snd).prodMk continuous_fst.snd)⟩
  have hmax : Continuous (fun p : (unitInterval × unitInterval) ×
      (X × unitInterval) => maxTime p.1.2 p.2.2) := by
    unfold maxTime
    fun_prop
  let h : C((unitInterval × unitInterval) × (X × unitInterval),
      Space (collapse f)) :=
    ⟨fun p => cylinder (collapse f)
        (cylinder f (p.2.1, shrinkTime p.1.1 p.2.2),
          maxTime p.1.2 p.2.2),
      (cylinder (collapse f)).continuous.comp
        (((cylinder f).continuous.comp
          (continuous_snd.fst.prodMk
            (continuous_shrinkTime.comp
              (continuous_fst.fst.prodMk continuous_snd.snd)))).prodMk hmax)⟩
  let z : C(unitInterval × unitInterval, Space (collapse f)) :=
    ⟨fun _ => apex (collapse f), continuous_const⟩
  refine liftParam f g h z ?_ ?_
  · intro p x
    change cylinder (collapse f) (base f (f x), p.2) =
      cylinder (collapse f)
        (cylinder f (x, shrinkTime p.1 0), maxTime p.2 0)
    simp
  · intro p x
    change cylinder (collapse f)
        (cylinder f (x, shrinkTime p.1 1), maxTime p.2 1) =
      apex (collapse f)
    simp

@[simp] theorem shrinkInner_base (f : C(X, Y)) [Nonempty X]
    (s v : unitInterval) (y : Y) :
    shrinkInner f ((s, v), base f y) =
      cylinder (collapse f) (base f y, v) := rfl

@[simp] theorem shrinkInner_cylinder (f : C(X, Y)) [Nonempty X]
    (s v u : unitInterval) (x : X) :
    shrinkInner f ((s, v), cylinder f (x, u)) =
      cylinder (collapse f)
        (cylinder f (x, shrinkTime s u), maxTime v u) := rfl

@[simp] theorem shrinkInner_apex (f : C(X, Y)) [Nonempty X]
    (s v : unitInterval) :
    shrinkInner f ((s, v), apex f) = apex (collapse f) := rfl

/-- At outer height one, the whole first cone maps to the outer apex. -/
theorem shrinkInner_outer_one (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (z : Space f) :
    shrinkInner f ((s, 1), z) = apex (collapse f) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · change shrinkInner f ((s, 1), base f y) = _
      simp
    · rcases q with ⟨x, u⟩ | q
      · change shrinkInner f ((s, 1), cylinder f (x, u)) = _
        simp
      · cases q
        rfl

/-- The initial inner shrink agrees with the final outer-height raise. -/
theorem shrinkInner_zero_eq_raiseInner_one (f : C(X, Y)) [Nonempty X]
    (v : unitInterval) (z : Space f) :
    shrinkInner f ((0, v), z) = raiseInner f ((1, v), z) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · change shrinkInner f ((0, v), base f y) =
        raiseInner f ((1, v), base f y)
      rfl
    · rcases q with ⟨x, u⟩ | q
      · change shrinkInner f ((0, v), cylinder f (x, u)) =
          raiseInner f ((1, v), cylinder f (x, u))
        simp
      · cases q
        change shrinkInner f ((0, v), apex f) =
          raiseInner f ((1, v), apex f)
        simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
