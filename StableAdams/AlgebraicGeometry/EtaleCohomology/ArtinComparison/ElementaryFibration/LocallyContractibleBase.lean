module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Covering.ContractibleFactor

@[expose] public section

/-!
# Locally contractible bases of elementary fibrations

The actual bases of elementary fibrations are
Zariski opens of `ℂᵐ` (complements of discriminants), so here the base is any space with small contractible
neighbourhoods:

* `LocContr V`: every neighbourhood of every point contains an open neighbourhood with a contraction to that point;
* `compOn D B`: the part of the complement of `D ⊆ V × ℂ` over `B ⊆ V`;
* **`locContr_of_isOpen`**: open subsets of real normed spaces are locally contractible (balls).
-/

noncomputable section

open unitInterval Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe uX

/-- Every neighbourhood of every point contains an open neighbourhood contracting to that point. -/
def LocContr (V : Type*) [TopologicalSpace V] : Prop :=
  ∀ (v₀ : V) (S : Set V), S ∈ 𝓝 v₀ → ∃ N : Set V, N ⊆ S ∧ IsOpen N ∧ ∃ h : v₀ ∈ N,
    ∃ c : C(I × N, N), (∀ w, c (0, w) = ⟨v₀, h⟩) ∧ ∀ w, c (1, w) = w

variable {V : Type*} [TopologicalSpace V] (D : Set (V × ℂ))

/-- The part of the complement of `D` over `B`. -/
abbrev compOn (B : Set V) : Set (V × ℂ) := {p | p.1 ∈ B ∧ p ∉ D}

variable {X : Type uX} [TopologicalSpace X] (π : X → V × ℂ)

/-- **Open subsets of real normed spaces are locally contractible** (straight-line contractions of small balls). -/
lemma locContr_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E} (hO : IsOpen O) :
    LocContr O := by
  intro v₀ S hS
  obtain ⟨S', hS', rfl⟩ : ∃ S' : Set E, S' ∈ 𝓝 (v₀ : E) ∧ Subtype.val ⁻¹' S' = S := by
    rw [nhds_subtype, Filter.mem_comap] at hS
    obtain ⟨S', hS', hsub⟩ := hS
    exact ⟨S' ∪ Subtype.val '' S, Filter.mem_of_superset hS' Set.subset_union_left, by
      ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.val_injective.eq_iff,
        exists_eq_right]
      exact ⟨fun h => h.elim (fun h => hsub h) id, Or.inr⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hS' (hO.mem_nhds v₀.2))
  let N : Set O := Subtype.val ⁻¹' Metric.ball (v₀ : E) r
  have hmem : ∀ x : I × N, (v₀ : E) + (x.1 : ℝ) • ((x.2 : E) - v₀) ∈ Metric.ball (v₀ : E) r :=
    fun x => ballContr_mem (v₀ : E) r (x.1, ⟨x.2.1.1, x.2.2⟩)
  have hmemO : ∀ x : I × N, (v₀ : E) + (x.1 : ℝ) • ((x.2 : E) - v₀) ∈ O := fun x => (hball (hmem x)).2
  refine ⟨N, fun x hx => (hball hx).1, isOpen_induced Metric.isOpen_ball,
    Metric.mem_ball_self hr, ⟨fun x => ⟨⟨_, hmemO x⟩, hmem x⟩, ?_⟩, fun w => ?_, fun w => ?_⟩
  · exact ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const))).subtype_mk
      _).subtype_mk _
  · apply Subtype.ext; apply Subtype.ext; simp
  · apply Subtype.ext; apply Subtype.ext; simp

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
