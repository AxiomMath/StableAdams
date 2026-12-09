module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.ShrinkBottomSuspension
public import StableAdams.Topology.Homotopy.MappingCone.Puppe.Raise
public import StableAdams.Topology.Homotopy.MappingCone.Puppe.ShrinkInnerCone

@[expose] public section

set_option backward.privateInPublic true

/-!
# Inner-height shrink on the iterated cone

This is the second jointly continuous Puppe deformation. It begins where
the outer-height normalization ends.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem shrinkBottom_attach (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (z : Space f) :
    shrinkBottom f (s, collapse f z) = shrinkInner f ((s, 0), z) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · let x₀ : X := Classical.choice ‹Nonempty X›
      change shrinkBottom f (s, collapse f (base f y)) =
        shrinkInner f ((s, 0), base f y)
      rw [collapse_base f y x₀, shrinkBottom_mk, shrinkInner_base,
          shrinkTime_inner_zero, ← base_eq_cylinder_zero f x₀,
          ← base_eq_cylinder_zero (collapse f) (base f (f x₀)),
          ← base_eq_cylinder_zero (collapse f) (base f y),
          collapse_base f (f x₀) x₀, collapse_base f y x₀]
    · rcases q with ⟨x, u⟩ | q
      · change shrinkBottom f (s, collapse f (cylinder f (x, u))) =
          shrinkInner f ((s, 0), cylinder f (x, u))
        rw [collapse_cylinder, shrinkBottom_mk, shrinkInner_cylinder,
            maxTime_zero_left]
      · cases q
        let x₀ : X := Classical.choice ‹Nonempty X›
        change shrinkBottom f (s, collapse f (apex f)) =
          shrinkInner f ((s, 0), apex f)
        rw [collapse_apex f x₀, shrinkBottom_mk, shrinkInner_apex,
            cylinder_one_eq_apex]

/-- The second Puppe deformation, jointly continuous in time and the
iterated-cone point. -/
def shrinkValue (f : C(X, Y)) [Nonempty X] :
    C(unitInterval × Space (collapse f), Space (collapse f)) := by
  let h : C(unitInterval × (Space f × unitInterval), Space (collapse f)) :=
    ⟨fun p => shrinkInner f ((p.1, p.2.2), p.2.1),
      (shrinkInner f).continuous.comp
        ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst)⟩
  let z : C(unitInterval, Space (collapse f)) :=
    ⟨fun _ => apex (collapse f), continuous_const⟩
  refine liftParam (collapse f) (shrinkBottom f) h z ?_ ?_
  · intro s c
    exact shrinkBottom_attach f s c
  · intro s c
    exact shrinkInner_outer_one f s c

@[simp] theorem shrinkValue_base (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (z : Suspension X) :
    shrinkValue f (s, base (collapse f) z) = shrinkBottom f (s, z) := rfl

@[simp] theorem shrinkValue_cylinder (f : C(X, Y)) [Nonempty X]
    (s v : unitInterval) (z : Space f) :
    shrinkValue f (s, cylinder (collapse f) (z, v)) =
      shrinkInner f ((s, v), z) := rfl

@[simp] theorem shrinkValue_apex (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) :
    shrinkValue f (s, apex (collapse f)) = apex (collapse f) := rfl

/-- The second deformation begins where the first ends. -/
theorem shrinkValue_zero_eq_raiseValue_one (f : C(X, Y)) [Nonempty X]
    (z : Space (collapse f)) :
    shrinkValue f (0, z) = raiseValue f (1, z) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with q | r
    · change shrinkValue f (0, base (collapse f) q) =
        raiseValue f (1, base (collapse f) q)
      rw [shrinkValue_base, raiseValue_base,
          shrinkBottom_zero_eq_raiseBottom_one]
    · rcases r with ⟨c, v⟩ | r
      · change shrinkValue f (0, cylinder (collapse f) (c, v)) =
          raiseValue f (1, cylinder (collapse f) (c, v))
        rw [shrinkValue_cylinder, raiseValue_cylinder,
            shrinkInner_zero_eq_raiseInner_one]
      · cases r
        rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
