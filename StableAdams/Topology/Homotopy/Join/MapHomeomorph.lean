module

public import StableAdams.Topology.Homotopy.Join.HopfConstructionNaturality
import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option backward.privateInPublic true

/-!
# Homeomorphic coordinate changes of the Hopf construction

The maps induced by homeomorphisms on the genuine join and suspension
quotients are homeomorphisms. Thus the exact Euclidean source and target
coordinate maps used in Hopf-construction naturality are homeomorphisms.
-/

noncomputable section

universe u₀ u₁ v₀ v₁

namespace TopologicalJoin

variable {X₀ : Type u₀} {X₁ : Type u₁} {Y₀ : Type v₀} {Y₁ : Type v₁}
variable [TopologicalSpace X₀] [TopologicalSpace X₁]
variable [TopologicalSpace Y₀] [TopologicalSpace Y₁]

/-- Homeomorphisms of both factors induce a homeomorphism of genuine
quotient joins. -/
def mapHomeomorph (a : X₀ ≃ₜ X₁) (b : Y₀ ≃ₜ Y₁) :
    TopologicalJoin X₀ Y₀ ≃ₜ TopologicalJoin X₁ Y₁ := by
  let af : C(X₀, X₁) := ⟨a, a.continuous⟩
  let bf : C(Y₀, Y₁) := ⟨b, b.continuous⟩
  let ai : C(X₁, X₀) := ⟨a.symm, a.symm.continuous⟩
  let bi : C(Y₁, Y₀) := ⟨b.symm, b.symm.continuous⟩
  let fwd := map af bf
  let bwd := map ai bi
  let e : TopologicalJoin X₀ Y₀ ≃ TopologicalJoin X₁ Y₁ := {
    toFun := fwd
    invFun := bwd
    left_inv := by
      intro q
      obtain ⟨x, t, y, rfl⟩ := exists_rep q
      simp [fwd, bwd, af, bf, ai, bi]
    right_inv := by
      intro q
      obtain ⟨x, t, y, rfl⟩ := exists_rep q
      simp [fwd, bwd, af, bf, ai, bi]
  }
  exact ⟨e, fwd.continuous, bwd.continuous⟩

@[simp] theorem mapHomeomorph_mk (a : X₀ ≃ₜ X₁) (b : Y₀ ≃ₜ Y₁)
    (x : X₀) (t : unitInterval) (y : Y₀) :
    mapHomeomorph a b (mk x t y) = mk (a x) t (b y) := rfl

end TopologicalJoin

namespace Suspension

variable {X₀ : Type u₀} {X₁ : Type u₁}
variable [TopologicalSpace X₀] [TopologicalSpace X₁]

/-- A homeomorphism induces a homeomorphism of genuine suspensions. -/
def mapHomeomorph (a : X₀ ≃ₜ X₁) : Suspension X₀ ≃ₜ Suspension X₁ := by
  let af : C(X₀, X₁) := ⟨a, a.continuous⟩
  let ai : C(X₁, X₀) := ⟨a.symm, a.symm.continuous⟩
  let fwd := map af
  let bwd := map ai
  let e : Suspension X₀ ≃ Suspension X₁ := {
    toFun := fwd
    invFun := bwd
    left_inv := by
      intro q
      obtain ⟨t, x, rfl⟩ := exists_rep q
      simp [fwd, bwd, af, ai]
    right_inv := by
      intro q
      obtain ⟨t, x, rfl⟩ := exists_rep q
      simp [fwd, bwd, af, ai]
  }
  exact ⟨e, fwd.continuous, bwd.continuous⟩

@[simp] theorem mapHomeomorph_mk (a : X₀ ≃ₜ X₁)
    (t : unitInterval) (x : X₀) :
    mapHomeomorph a (mk t x) = mk t (a x) := rfl

end Suspension

namespace SphereHopfConstruction

private abbrev sphere (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

end SphereHopfConstruction
