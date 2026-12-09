/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Injective sheets of a covering are contractible

`sheet_contractible`: for `f` a covering over `O`, an open set `V` over `O` on which `f` is
injective, with image a contractible `U`, is homeomorphic to `U` and hence contractible.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology MvPolynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section sheet

variable {X : Type*} [TopologicalSpace X] {m' : ℕ} {f : X → (Fin m' → ℂ)} {O : Set (Fin m' → ℂ)}

/-- **An injective sheet of a covering is homeomorphic to its image**; in particular it is contractible when the
image is. -/
theorem sheet_contractible (hfc : Continuous f) (hf : IsCoveringMapOn f O) {V : Set X} (hV : IsOpen V)
    (hVO : V ⊆ f ⁻¹' O) (hinj : Set.InjOn f V) {U : Set (Fin m' → ℂ)} (hU : f '' V = U)
    [ContractibleSpace U] : ContractibleSpace V := by
  have hloc := hf.isLocalHomeomorphOn
  have himgOpen : ∀ S ⊆ V, IsOpen S → IsOpen (f '' S) := by
    intro S hSV hS
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨φ, hxφ, hfφ⟩ := hloc x (hVO (hSV hxS))
    refine ⟨φ '' (S ∩ φ.source), ?_, φ.isOpen_image_of_subset_source (hS.inter φ.open_source)
      Set.inter_subset_right, ⟨x, ⟨hxS, hxφ⟩, by rw [hfφ]⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, by rw [hfφ]⟩
  let e : V ≃ U := (Equiv.Set.imageOfInjOn f V hinj).trans (Equiv.subtypeEquivRight fun y => by rw [hU])
  have he : ∀ x : V, (e x : Fin m' → ℂ) = f x.1 := fun _ => rfl
  have hc : Continuous e := by
    rw [continuous_induced_rng]
    change Continuous fun x : V => (e x : Fin m' → ℂ)
    simp only [he]
    exact hfc.comp continuous_subtype_val
  have ho : IsOpenMap e := by
    intro S hS
    have hT : IsOpen (Subtype.val '' S : Set X) := hV.isOpenMap_subtype_val S hS
    have hTV : (Subtype.val '' S : Set X) ⊆ V := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have heq : e '' S = Subtype.val ⁻¹' (f '' (Subtype.val '' S)) := by
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, ⟨x, hx, rfl⟩, (he x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxu⟩
        exact ⟨x, hx, Subtype.ext ((he x).trans hxu)⟩
    rw [heq]
    exact (himgOpen _ hTV hT).preimage continuous_subtype_val
  exact (e.toHomeomorphOfContinuousOpen hc ho).contractibleSpace

end sheet

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
