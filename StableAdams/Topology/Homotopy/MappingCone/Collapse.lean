module

public import StableAdams.Topology.Homotopy.MappingCone.Basic
public import StableAdams.Topology.Homotopy.Join.Suspension

import all TauCeti.AlgebraicTopology.Singular.Excision

@[expose] public section

/-!
# Collapsing the target of a topological mapping cone

The continuous map below sends the target of a mapping cone to the lower
suspension pole and keeps the cylinder coordinate.  The nonempty-domain
hypothesis supplies representatives of the two suspension poles.
The resulting base-quotient homeomorphism is topological; no cofiber
long exact sequence or cohomology calculation is asserted here.
-/

noncomputable section

universe u v

namespace StableAdams.SphereKTheory.TopologicalMappingCone

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The canonical map from a mapping cone to the suspension of its domain.
It collapses the target to the lower pole. -/
def collapse (f : C(X, Y)) [Nonempty X] : C(Space f, Suspension X) := by
  let x₀ : X := Classical.choice ‹Nonempty X›
  let g : C(Y, Suspension X) := ⟨fun _ => Suspension.mk 0 x₀, continuous_const⟩
  let h : C(X × unitInterval, Suspension X) :=
    ⟨fun p => Suspension.mk p.2 p.1,
      Suspension.continuous_mk.comp (continuous_snd.prodMk continuous_fst)⟩
  apply lift f g h (Suspension.mk 1 x₀)
  · intro x
    exact Suspension.mk_zero x₀ x
  · intro x
    exact Suspension.mk_one x x₀

@[simp] theorem collapse_base (f : C(X, Y)) [Nonempty X] (y : Y) (x : X) :
    collapse f (base f y) = Suspension.mk 0 x := by
  change Suspension.mk 0 (Classical.choice ‹Nonempty X›) = Suspension.mk 0 x
  exact Suspension.mk_zero _ _

@[simp] theorem collapse_cylinder (f : C(X, Y)) [Nonempty X]
    (x : X) (t : unitInterval) :
    collapse f (cylinder f (x, t)) = Suspension.mk t x := rfl

@[simp] theorem collapse_apex (f : C(X, Y)) [Nonempty X] (x : X) :
    collapse f (apex f) = Suspension.mk 1 x := by
  change Suspension.mk 1 (Classical.choice ‹Nonempty X›) = Suspension.mk 1 x
  exact (Suspension.mk_one x _).symm

end StableAdams.SphereKTheory.TopologicalMappingCone

namespace StableAdams.SphereKTheory.TopologicalMappingCone

namespace BaseQuotient

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The additional generating identifications that collapse every point of
the target copy of `Y` to one point. -/
def Rel (f : C(X, Y)) (a b : Space f) : Prop :=
  ∃ y y' : Y, a = base f y ∧ b = base f y'

/-- The mapping cone with its entire target copy collapsed to a point. -/
def Space (f : C(X, Y)) : Type (max u v) := Quot (Rel f)

instance (f : C(X, Y)) : TopologicalSpace (Space f) :=
  inferInstanceAs (TopologicalSpace (Quot (Rel f)))

/-- The quotient projection. -/
def projection (f : C(X, Y)) : C(TopologicalMappingCone.Space f, Space f) :=
  ⟨fun z => Quot.mk (Rel f) z, continuous_quot_mk⟩

@[simp] theorem projection_base (f : C(X, Y)) (y y' : Y) :
    projection f (base f y) = projection f (base f y') :=
  Quot.sound ⟨y, y', rfl, rfl⟩

/-- The collapse map descends through the base quotient. -/
def toSuspension (f : C(X, Y)) [Nonempty X] : C(Space f, Suspension X) := by
  have hrel : ∀ a b : TopologicalMappingCone.Space f, Rel f a b →
      collapse f a = collapse f b := by
    intro a b hab
    obtain ⟨y, y', rfl, rfl⟩ := hab
    calc
      collapse f (base f y) = Suspension.mk 0 (Classical.choice ‹Nonempty X›) :=
        collapse_base f y _
      _ = collapse f (base f y') := (collapse_base f y' _).symm
  exact ⟨Quot.lift (collapse f) hrel,
    continuous_quot_lift hrel (collapse f).continuous⟩

@[simp] theorem toSuspension_projection (f : C(X, Y)) [Nonempty X]
    (z : TopologicalMappingCone.Space f) :
    toSuspension f (projection f z) = collapse f z := rfl

/-- The inverse map sends a suspension point to its cylinder representative
in the base-collapsed mapping cone. -/
def fromSuspension (f : C(X, Y)) : C(Suspension X, Space f) := by
  let g : unitInterval × X → Space f :=
    fun p => projection f (cylinder f (p.2, p.1))
  have hg0 (x y : X) : g (0, x) = g (0, y) := by
    change projection f (cylinder f (x, 0)) = projection f (cylinder f (y, 0))
    rw [← base_eq_cylinder_zero f x, ← base_eq_cylinder_zero f y]
    exact projection_base f (f x) (f y)
  have hg1 (x y : X) : g (1, x) = g (1, y) := by
    change projection f (cylinder f (x, 1)) = projection f (cylinder f (y, 1))
    rw [cylinder_one_eq_apex f x, cylinder_one_eq_apex f y]
  have hrel : ∀ a b : unitInterval × X, Suspension.Rel X a b → g a = g b := by
    intro a b hab
    obtain ⟨ht, h0 | h1 | hx⟩ := hab
    · rw [show a = (0, a.2) from Prod.ext h0 rfl,
          show b = (0, b.2) from Prod.ext (ht.symm.trans h0) rfl]
      exact hg0 _ _
    · rw [show a = (1, a.2) from Prod.ext h1 rfl,
          show b = (1, b.2) from Prod.ext (ht.symm.trans h1) rfl]
      exact hg1 _ _
    · exact congrArg g (Prod.ext ht hx)
  have hg : Continuous g :=
    (projection f).continuous.comp
      ((cylinder f).continuous.comp (continuous_snd.prodMk continuous_fst))
  exact ⟨Suspension.lift g hrel, Suspension.continuous_lift g hrel hg⟩

@[simp] theorem fromSuspension_mk (f : C(X, Y)) (t : unitInterval) (x : X) :
    fromSuspension f (Suspension.mk t x) = projection f (cylinder f (x, t)) := rfl

/-- Lifting to the suspension and then descending is the identity after the
target of the mapping cone is collapsed. -/
theorem fromSuspension_toSuspension (f : C(X, Y)) [Nonempty X]
    (z : Space f) :
    fromSuspension f (toSuspension f z) = z := by
  induction z using Quot.inductionOn with
  | _ c =>
    induction c using Quot.inductionOn with
    | _ raw =>
      rcases raw with y | a
      · let x₀ : X := Classical.choice ‹Nonempty X›
        change fromSuspension f (toSuspension f (projection f (base f y))) =
          projection f (base f y)
        rw [toSuspension_projection, collapse_base f y x₀, fromSuspension_mk,
          ← base_eq_cylinder_zero f x₀]
        exact projection_base f (f x₀) y
      · rcases a with p | u
        · rcases p with ⟨x, t⟩
          change fromSuspension f (toSuspension f (projection f (cylinder f (x, t)))) =
            projection f (cylinder f (x, t))
          rw [toSuspension_projection, collapse_cylinder, fromSuspension_mk]
        · cases u
          let x₀ : X := Classical.choice ‹Nonempty X›
          change fromSuspension f (toSuspension f (projection f (apex f))) =
            projection f (apex f)
          rw [toSuspension_projection, collapse_apex f x₀, fromSuspension_mk,
            cylinder_one_eq_apex]

end BaseQuotient

end StableAdams.SphereKTheory.TopologicalMappingCone
