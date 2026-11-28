module

public import StableAdams.Topology.Homotopy.Join.Basic
public import StableAdams.Topology.Homotopy.MappingCone.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The characteristic cone map of a topological mapping cone

The join with a point is a quotient model of the cone on a space.  Its
canonical map into a mapping cone sends the bottom to the attaching map
and the cone tip to the mapping-cone apex.
-/

noncomputable section

universe u v

namespace StableAdams.SphereKTheory.ConeCharacteristic

variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Cylinder representatives of the cone on `X` map to the corresponding
cylinder representatives in the mapping cone of `f`. -/
def representative (f : C(X, Y)) :
    (X × unitInterval) × PUnit.{1} → StableAdams.SphereKTheory.TopologicalMappingCone.Space f :=
  fun p => StableAdams.SphereKTheory.TopologicalMappingCone.cylinder f p.1

lemma representative_respects (f : C(X, Y))
    (a b : (X × unitInterval) × PUnit.{1})
    (h : TopologicalJoin.Rel X PUnit.{1} a b) :
    representative f a = representative f b := by
  rcases a with ⟨⟨x, t⟩, u⟩
  rcases b with ⟨⟨y, s⟩, v⟩
  obtain ⟨ht, hx, _⟩ := h
  change t = s at ht
  subst s
  change t = 1 ∨ x = y at hx
  rcases hx with h1 | hxy
  · simp [representative, h1,
      StableAdams.SphereKTheory.TopologicalMappingCone.cylinder_one_eq_apex]
  · simp [representative, hxy]

lemma continuous_representative (f : C(X, Y)) :
    Continuous (representative f) :=
  (StableAdams.SphereKTheory.TopologicalMappingCone.cylinder f).continuous.comp continuous_fst

/-- The genuine continuous characteristic map from the cone on `X` to the
mapping cone of `f`. -/
def coneMap (f : C(X, Y)) :
    C(TopologicalJoin X PUnit.{1}, StableAdams.SphereKTheory.TopologicalMappingCone.Space f) :=
  ⟨TopologicalJoin.lift (representative f) (representative_respects f),
    TopologicalJoin.continuous_lift (representative f)
      (representative_respects f) (continuous_representative f)⟩

@[simp] theorem coneMap_mk (f : C(X, Y)) (x : X)
    (t : unitInterval) (u : PUnit.{1}) :
    coneMap f (TopologicalJoin.mk x t u) =
      StableAdams.SphereKTheory.TopologicalMappingCone.cylinder f (x, t) := rfl

/-- At time zero, the characteristic map is exactly the attaching map. -/
theorem coneMap_bottom (f : C(X, Y)) (x : X) (u : PUnit.{1}) :
    coneMap f (TopologicalJoin.mk x 0 u) =
      StableAdams.SphereKTheory.TopologicalMappingCone.base f (f x) := by
  rw [coneMap_mk]
  exact (StableAdams.SphereKTheory.TopologicalMappingCone.base_eq_cylinder_zero f x).symm

end StableAdams.SphereKTheory.ConeCharacteristic
