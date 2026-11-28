module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.RaiseBottomSuspension
public import StableAdams.Topology.Homotopy.MappingCone.Puppe.RaiseInnerCone

@[expose] public section

set_option backward.privateInPublic true

/-!
# Outer-height normalization of the iterated cone

The quotient-compatible family raises the outer height to the maximum of
the original outer and inner heights. Its initial time is the identity.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem raiseBottom_attach (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (z : Space f) :
    raiseBottom f (s, collapse f z) = raiseInner f ((s, 0), z) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · let x₀ : X := Classical.choice ‹Nonempty X›
      change raiseBottom f (s, collapse f (base f y)) =
        raiseInner f ((s, 0), base f y)
      rw [collapse_base f y x₀, raiseBottom_mk, raiseInner_base,
          bottomRaiseTime_inner_zero,
          ← base_eq_cylinder_zero f x₀,
          ← base_eq_cylinder_zero (collapse f) (base f (f x₀)),
          ← base_eq_cylinder_zero (collapse f) (base f y),
          collapse_base f (f x₀) x₀, collapse_base f y x₀]
    · rcases q with ⟨x, u⟩ | q
      · change raiseBottom f (s, collapse f (cylinder f (x, u))) =
          raiseInner f ((s, 0), cylinder f (x, u))
        rw [collapse_cylinder, raiseBottom_mk, raiseInner_cylinder,
            raiseTime_outer_zero]
      · cases q
        let x₀ : X := Classical.choice ‹Nonempty X›
        change raiseBottom f (s, collapse f (apex f)) =
          raiseInner f ((s, 0), apex f)
        rw [collapse_apex f x₀, raiseBottom_mk, raiseInner_apex,
            raiseTime_outer_zero, cylinder_one_eq_apex f x₀]

/-- The first Puppe deformation, jointly continuous in time and the
iterated-cone point. -/
def raiseValue (f : C(X, Y)) [Nonempty X] :
    C(unitInterval × Space (collapse f), Space (collapse f)) := by
  let h : C(unitInterval × (Space f × unitInterval), Space (collapse f)) :=
    ⟨fun p => raiseInner f ((p.1, p.2.2), p.2.1),
      (raiseInner f).continuous.comp
        ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst)⟩
  let z : C(unitInterval, Space (collapse f)) :=
    ⟨fun _ => apex (collapse f), continuous_const⟩
  refine liftParam (collapse f) (raiseBottom f) h z ?_ ?_
  · intro s c
    exact raiseBottom_attach f s c
  · intro s c
    exact raiseInner_outer_one f s c

@[simp] theorem raiseValue_base (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (z : Suspension X) :
    raiseValue f (s, base (collapse f) z) = raiseBottom f (s, z) := rfl

@[simp] theorem raiseValue_cylinder (f : C(X, Y)) [Nonempty X]
    (s v : unitInterval) (z : Space f) :
    raiseValue f (s, cylinder (collapse f) (z, v)) =
      raiseInner f ((s, v), z) := rfl

@[simp] theorem raiseValue_apex (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) :
    raiseValue f (s, apex (collapse f)) = apex (collapse f) := rfl

private theorem raiseInner_zero (f : C(X, Y)) [Nonempty X]
    (v : unitInterval) (z : Space f) :
    raiseInner f ((0, v), z) = cylinder (collapse f) (z, v) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · change raiseInner f ((0, v), base f y) = _
      rfl
    · rcases q with ⟨x, u⟩ | q
      · change raiseInner f ((0, v), cylinder f (x, u)) = _
        simp <;> rfl
      · cases q
        change raiseInner f ((0, v), apex f) = _
        simp <;> rfl

/-- The outer-height normalization starts at the identity. -/
theorem raiseValue_zero (f : C(X, Y)) [Nonempty X]
    (z : Space (collapse f)) :
    raiseValue f (0, z) = z := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with q | r
    · change raiseValue f (0, base (collapse f) q) = _
      rw [raiseValue_base, raiseBottom_zero]
      rfl
    · rcases r with ⟨c, v⟩ | r
      · change raiseValue f (0, cylinder (collapse f) (c, v)) = _
        rw [raiseValue_cylinder, raiseInner_zero]
        rfl
      · cases r
        rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
