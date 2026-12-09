module

public import StableAdams.Topology.Homotopy.Join.Suspension
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Naturality of the quotient Hopf construction

Continuous maps induce maps on the genuine topological join and suspension
quotients.  The quotient Hopf construction `TopologicalJoin.toSuspension`
commutes with these maps, as an equality of bundled continuous maps.
-/

universe u₀ u₁ v₀ v₁ w₀ w₁

namespace TopologicalJoin

variable {X₀ : Type u₀} {X₁ : Type u₁} {Y₀ : Type v₀} {Y₁ : Type v₁}
variable [TopologicalSpace X₀] [TopologicalSpace X₁]
variable [TopologicalSpace Y₀] [TopologicalSpace Y₁]

/-- A pair of continuous maps induces a continuous map of topological joins. -/
def map (a : ContinuousMap X₀ X₁) (b : ContinuousMap Y₀ Y₁) :
    ContinuousMap (TopologicalJoin X₀ Y₀) (TopologicalJoin X₁ Y₁) := by
  let f : (X₀ × unitInterval) × Y₀ → (X₁ × unitInterval) × Y₁ :=
    fun p => ((a p.1.1, p.1.2), b p.2)
  have hf : ∀ p q, Rel X₀ Y₀ p q → Rel X₁ Y₁ (f p) (f q) := by
    intro p q hpq
    obtain ⟨ht, hx, hy⟩ := hpq
    refine ⟨ht, ?_, ?_⟩
    · rcases hx with h1 | hxy
      · exact Or.inl h1
      · exact Or.inr (congrArg a hxy)
    · rcases hy with h0 | hxy
      · exact Or.inl h0
      · exact Or.inr (congrArg b hxy)
  exact ⟨Quot.map f hf, continuous_quot_map hf (by fun_prop)⟩

@[simp] theorem map_mk (a : ContinuousMap X₀ X₁) (b : ContinuousMap Y₀ Y₁)
    (x : X₀) (t : unitInterval) (y : Y₀) :
    map a b (mk x t y) = mk (a x) t (b y) := rfl

end TopologicalJoin

namespace Suspension

variable {X₀ : Type u₀} {X₁ : Type u₁}
variable [TopologicalSpace X₀] [TopologicalSpace X₁]

/-- A continuous map induces a continuous map of topological suspensions. -/
def map (a : ContinuousMap X₀ X₁) :
    ContinuousMap (Suspension X₀) (Suspension X₁) := by
  let f : unitInterval × X₀ → unitInterval × X₁ :=
    fun p => (p.1, a p.2)
  have hf : ∀ p q, Rel X₀ p q → Rel X₁ (f p) (f q) := by
    intro p q hpq
    obtain ⟨ht, hc⟩ := hpq
    refine ⟨ht, ?_⟩
    rcases hc with h0 | h1 | hxy
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (congrArg a hxy))
  exact ⟨Quot.map f hf, continuous_quot_map hf (by fun_prop)⟩

@[simp] theorem map_mk (a : ContinuousMap X₀ X₁)
    (t : unitInterval) (x : X₀) :
    map a (mk t x) = mk t (a x) := rfl

end Suspension

namespace TopologicalJoin

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The continuous map underlying a homeomorphism. -/
def homeomorphMap (e : X ≃ₜ Y) : ContinuousMap X Y :=
  ⟨e, e.continuous⟩

end TopologicalJoin
