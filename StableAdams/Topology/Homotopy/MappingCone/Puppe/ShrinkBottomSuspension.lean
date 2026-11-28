module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.RaiseBottomSuspension

@[expose] public section

set_option backward.privateInPublic true

/-!
# Shrinking the inner height on the bottom suspension
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def shrinkBottomRaw (f : C(X, Y)) [Nonempty X] :
    C(unitInterval × (unitInterval × X), Space (collapse f)) :=
  ⟨fun p => cylinder (collapse f)
      (cylinder f (p.2.2, shrinkTime p.1 p.2.1), p.2.1),
    (cylinder (collapse f)).continuous.comp
      (((cylinder f).continuous.comp
          (continuous_snd.snd.prodMk
            (continuous_shrinkTime.comp
              (continuous_fst.prodMk continuous_snd.fst)))).prodMk
        continuous_snd.fst)⟩

private theorem shrinkBottomRaw_zero (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (x y : X) :
    shrinkBottomRaw f (s, (0, x)) = shrinkBottomRaw f (s, (0, y)) := by
  change cylinder (collapse f) (cylinder f (x, shrinkTime s 0), 0) =
    cylinder (collapse f) (cylinder f (y, shrinkTime s 0), 0)
  rw [shrinkTime_inner_zero,
      ← base_eq_cylinder_zero f x, ← base_eq_cylinder_zero f y,
      ← base_eq_cylinder_zero (collapse f) (base f (f x)),
      ← base_eq_cylinder_zero (collapse f) (base f (f y)),
      collapse_base f (f x) (Classical.choice ‹Nonempty X›),
      collapse_base f (f y) (Classical.choice ‹Nonempty X›)]

private theorem shrinkBottomRaw_one (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (x y : X) :
    shrinkBottomRaw f (s, (1, x)) = shrinkBottomRaw f (s, (1, y)) := by
  change cylinder (collapse f) (cylinder f (x, shrinkTime s 1), 1) =
    cylinder (collapse f) (cylinder f (y, shrinkTime s 1), 1)
  rw [cylinder_one_eq_apex, cylinder_one_eq_apex]

private theorem shrinkBottomRaw_respects (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (a b : unitInterval × X) (h : Suspension.Rel X a b) :
    shrinkBottomRaw f (s, a) = shrinkBottomRaw f (s, b) := by
  rcases h with ⟨ht, hz | ho | hx⟩
  · rw [show a = (0, a.2) from Prod.ext hz rfl,
        show b = (0, b.2) from Prod.ext (ht.symm.trans hz) rfl]
    exact shrinkBottomRaw_zero f s a.2 b.2
  · rw [show a = (1, a.2) from Prod.ext ho rfl,
        show b = (1, b.2) from Prod.ext (ht.symm.trans ho) rfl]
    exact shrinkBottomRaw_one f s a.2 b.2
  · exact congrArg (fun q => shrinkBottomRaw f (s, q)) (Prod.ext ht hx)

/-- The jointly continuous bottom-suspension part of the second Puppe
deformation. -/
def shrinkBottom (f : C(X, Y)) [Nonempty X] :
    C(unitInterval × Suspension X, Space (collapse f)) :=
  Suspension.liftParam (shrinkBottomRaw f) (shrinkBottomRaw_respects f)

@[simp] theorem shrinkBottom_mk (f : C(X, Y)) [Nonempty X]
    (s u : unitInterval) (x : X) :
    shrinkBottom f (s, Suspension.mk u x) =
      cylinder (collapse f) (cylinder f (x, shrinkTime s u), u) := rfl

/-- The second deformation starts where the first ends on the bottom
suspension. -/
theorem shrinkBottom_zero_eq_raiseBottom_one (f : C(X, Y)) [Nonempty X]
    (z : Suspension X) :
    shrinkBottom f (0, z) = raiseBottom f (1, z) := by
  rcases Suspension.exists_rep z with ⟨u, x, rfl⟩
  simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
