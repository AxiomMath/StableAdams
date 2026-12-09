module

public import StableAdams.Topology.Homotopy.MappingCone.Basic
import all TauCeti.Topology.Homotopy.Extension.Basic

import all TauCeti.AlgebraicTopology.Singular.Excision

@[expose] public section

set_option backward.privateInPublic true

/-!
# Height and a collar of the base of a mapping cone

The height is zero exactly on the base image.  A deformation of a lower
cylinder neighborhood will be added below; any use as a quotient-cohomology
comparison still requires a theorem connecting such geometry to singular
cohomology.
-/

noncomputable section

namespace StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Height in the mapping cone: zero on the base, the cylinder coordinate
on the cylinder, and one at the apex. -/
def height (f : C(X, Y)) : C(Space f, unitInterval) := by
  apply lift f
    ⟨fun _ => 0, continuous_const⟩
    ⟨fun p => p.2, continuous_snd⟩
    1
  · intro x
    rfl
  · intro x
    rfl

@[simp] theorem height_base (f : C(X, Y)) (y : Y) :
    height f (base f y) = 0 := rfl

@[simp] theorem height_cylinder (f : C(X, Y)) (x : X) (t : unitInterval) :
    height f (cylinder f (x, t)) = t := rfl

@[simp] theorem height_apex (f : C(X, Y)) : height f (apex f) = 1 := rfl

/-- The base image is exactly the zero-height fiber. -/
theorem range_base_eq_height_zero (f : C(X, Y)) :
    Set.range (base f) = {z : Space f | height f z = 0} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hz
    induction z using Quot.inductionOn with
    | _ a =>
      rcases a with y | a
      · exact ⟨y, rfl⟩
      · rcases a with p | u
        · rcases p with ⟨x, t⟩
          change t = 0 at hz
          subst t
          exact ⟨f x, base_eq_cylinder_zero f x⟩
        · cases u
          have : (1 : unitInterval) = 0 := hz
          norm_num at this

/-- The mapping-cone base image is closed without a Hausdorff assumption on
the cone. -/
theorem isClosed_range_base (f : C(X, Y)) : IsClosed (Set.range (base f)) := by
  rw [range_base_eq_height_zero]
  exact isClosed_singleton.preimage (height f).continuous


/-- Radius function for the lower cylinder collar.  It is less than one
exactly below height one half and zero exactly at height zero. -/
def collarRadius (t : unitInterval) : unitInterval :=
  ⟨min 1 (2 * (t : ℝ)), by
    constructor
    · apply le_min
      · exact zero_le_one
      · nlinarith [t.2.1]
    · exact min_le_left _ _⟩

theorem continuous_collarRadius : Continuous collarRadius := by
  unfold collarRadius
  fun_prop

@[simp] theorem collarRadius_zero : collarRadius 0 = 0 := by
  ext
  norm_num [collarRadius]

/-- The radius is below one exactly on the lower half of the cylinder. -/
theorem collarRadius_lt_one_iff (t : unitInterval) :
    (collarRadius t : ℝ) < 1 ↔ (t : ℝ) < 1 / 2 := by
  change min (1 : ℝ) (2 * (t : ℝ)) < 1 ↔ _
  rw [min_lt_iff]
  constructor
  · rintro (h | h)
    · norm_num at h
    · linarith
  · intro h
    right
    linarith

end StableAdams.SphereKTheory.TopologicalMappingCone
