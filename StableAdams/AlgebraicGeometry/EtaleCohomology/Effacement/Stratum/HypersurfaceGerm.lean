/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contractible sheets of a covering

`exists_contractible_nbhd`: at every point over an open `O ⊆ ℂ^{m'}`, a covering over `O` has
arbitrarily small contractible open neighbourhoods lying over `O` (sheets over balls).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology MvPolynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section sheets

variable {X : Type*} [TopologicalSpace X] {m' : ℕ} {f : X → (Fin m' → ℂ)} {O : Set (Fin m' → ℂ)}

/-- **Contractible sheets.** A covering over an open `O` has, at every point over `O`, arbitrarily small contractible
open neighbourhoods lying over `O`. -/
theorem exists_contractible_nbhd (hfc : Continuous f) (hf : IsCoveringMapOn f O) (hO : IsOpen O) {x : X}
    (hx : f x ∈ O) {W : Set X} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ V ⊆ f ⁻¹' O ∧ ContractibleSpace V := by
  obtain ⟨φ, hxφ, -⟩ := hf.isLocalHomeomorphOn x hx
  set S : Set X := W ∩ φ.source ∩ f ⁻¹' O with hSdef
  have hS : IsOpen S := (hW.inter φ.open_source).inter (hO.preimage hfc)
  have hSsrc : S ⊆ φ.source := fun y hy => hy.1.2
  have hxS : x ∈ S := ⟨⟨hxW, hxφ⟩, hx⟩
  have hφS : IsOpen (φ '' S) := φ.isOpen_image_of_subset_source hS hSsrc
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hφS (φ x) ⟨x, hxS, rfl⟩
  set V : Set X := S ∩ (φ.source ∩ φ ⁻¹' Metric.ball (φ x) ε) with hVdef
  have hV : IsOpen V := hS.inter (φ.isOpen_inter_preimage Metric.isOpen_ball)
  have hVsrc : V ⊆ φ.source := fun y hy => hy.2.1
  have himg : φ '' V = Metric.ball (φ x) ε := by
    ext b
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.2.2
    · intro hb
      obtain ⟨s, hs, rfl⟩ := hB hb
      exact ⟨s, ⟨hs, hSsrc hs, hb⟩, rfl⟩
  have : ContractibleSpace (Metric.ball (φ x) ε) :=
    (convex_ball (φ x) ε).contractibleSpace ⟨φ x, Metric.mem_ball_self hε⟩
  refine ⟨V, hV, ⟨hxS, hxφ, Set.mem_preimage.2 (Metric.mem_ball_self hε)⟩, fun y hy => hy.1.1.1, fun y hy => hy.1.2, ?_⟩
  exact (φ.homeomorphOfImageSubsetSource hVsrc himg).contractibleSpace

end sheets

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
