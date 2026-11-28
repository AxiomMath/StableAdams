module

public import StableAdams.Topology.Homotopy.Join.SuspensionParametrizedLift
public import StableAdams.Topology.Homotopy.MappingCone.Puppe.HeightFormulas

@[expose] public section

set_option backward.privateInPublic true

/-!
# Raising the outer height on the bottom suspension

A quotient-compatible formula sends a suspension point of inner height
`u` into the outer cone at interpolated height `blend(0,u,s)`.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def raiseBottomRaw (f : C(X, Y)) [Nonempty X] :
    C(unitInterval × (unitInterval × X), Space (collapse f)) :=
  ⟨fun p => cylinder (collapse f)
      (cylinder f (p.2.2, p.2.1), bottomRaiseTime p.1 p.2.1),
    (cylinder (collapse f)).continuous.comp
      (((cylinder f).continuous.comp
          (continuous_snd.snd.prodMk continuous_snd.fst)).prodMk
        (continuous_bottomRaiseTime.comp
          (continuous_fst.prodMk continuous_snd.fst)))⟩

private theorem raiseBottomRaw_zero (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (x y : X) :
    raiseBottomRaw f (s, (0, x)) = raiseBottomRaw f (s, (0, y)) := by
  change cylinder (collapse f) (cylinder f (x, 0), bottomRaiseTime s 0) =
    cylinder (collapse f) (cylinder f (y, 0), bottomRaiseTime s 0)
  rw [bottomRaiseTime_inner_zero,
      ← base_eq_cylinder_zero f x, ← base_eq_cylinder_zero f y,
      ← base_eq_cylinder_zero (collapse f) (base f (f x)),
      ← base_eq_cylinder_zero (collapse f) (base f (f y)),
      collapse_base f (f x) (Classical.choice ‹Nonempty X›),
      collapse_base f (f y) (Classical.choice ‹Nonempty X›)]

private theorem raiseBottomRaw_one (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (x y : X) :
    raiseBottomRaw f (s, (1, x)) = raiseBottomRaw f (s, (1, y)) := by
  change cylinder (collapse f) (cylinder f (x, 1), bottomRaiseTime s 1) =
    cylinder (collapse f) (cylinder f (y, 1), bottomRaiseTime s 1)
  rw [cylinder_one_eq_apex f x, cylinder_one_eq_apex f y]

private theorem raiseBottomRaw_respects (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (a b : unitInterval × X) (h : Suspension.Rel X a b) :
    raiseBottomRaw f (s, a) = raiseBottomRaw f (s, b) := by
  rcases h with ⟨ht, hz | ho | hx⟩
  · rw [show a = (0, a.2) from Prod.ext hz rfl,
        show b = (0, b.2) from Prod.ext (ht.symm.trans hz) rfl]
    exact raiseBottomRaw_zero f s a.2 b.2
  · rw [show a = (1, a.2) from Prod.ext ho rfl,
        show b = (1, b.2) from Prod.ext (ht.symm.trans ho) rfl]
    exact raiseBottomRaw_one f s a.2 b.2
  · exact congrArg (fun q => raiseBottomRaw f (s, q)) (Prod.ext ht hx)

/-- The jointly continuous bottom-suspension part of the first Puppe
deformation. -/
def raiseBottom (f : C(X, Y)) [Nonempty X] :
    C(unitInterval × Suspension X, Space (collapse f)) :=
  Suspension.liftParam (raiseBottomRaw f) (raiseBottomRaw_respects f)

@[simp] theorem raiseBottom_mk (f : C(X, Y)) [Nonempty X]
    (s u : unitInterval) (x : X) :
    raiseBottom f (s, Suspension.mk u x) =
      cylinder (collapse f) (cylinder f (x, u), bottomRaiseTime s u) := rfl

/-- At deformation time zero, the bottom suspension is included as the
outer-cone base. -/
theorem raiseBottom_zero (f : C(X, Y)) [Nonempty X]
    (z : Suspension X) :
    raiseBottom f (0, z) = base (collapse f) z := by
  rcases Suspension.exists_rep z with ⟨u, x, rfl⟩
  rw [raiseBottom_mk, bottomRaiseTime_zero,
      ← base_eq_cylinder_zero (collapse f) (cylinder f (x, u)),
      collapse_cylinder]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
