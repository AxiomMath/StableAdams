module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.Existence
public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.SubcomplexComplement
import StableAdams.Geometry.RealAlgebraic.Triangulation.TriangulatedBase

@[expose] public section

noncomputable section

open Set Topology
open StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace StableAdams.AnalyticFiniteHomology

open Polyhedron

lemma finiteHomology_closedFaceComplement (k : Type) [Field k] [Finite k] (L : OSC)
    (D : Set (L.V → ℝ)) (hD : IsClosed D)
    (hface : ∀ σ ∈ L.faces, (L.openSimplex σ ∩ D).Nonempty → L.openSimplex σ ⊆ D) :
    HasFiniteHomology k (TopCat.of ↥{t : L.real | t.1 ∉ D}) := by
  let A : Set (Finset L.V) := {σ | σ ∈ L.faces ∧ L.openSimplex σ ⊆ D}
  have hdown : ∀ σ ∈ A, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ A := by
    intro σ hσ τ hτσ hτ
    refine ⟨L.down σ hσ.1 τ hτσ hτ, ?_⟩
    have hc : L.closedSimp σ ⊆ D := by
      rw [← L.closure_openSimplex hσ.1]
      exact closure_minimal hσ.2 hD
    exact (L.openSimplex_subset_closedSimp τ).trans ((L.closedSimp_mono hτσ).trans hc)
  have heq : {t : L.real | t.1 ∉ D} = (faceRegion L A)ᶜ := by
    ext t
    change (t.1 ∉ D) ↔ ¬ (L.supp t.1 ∈ A)
    have hiff : t.1 ∈ D ↔ L.supp t.1 ∈ A := by
      constructor
      · intro ht
        exact ⟨t.2.2.2, hface _ t.2.2.2 ⟨t.1, ⟨t.2, rfl⟩, ht⟩⟩
      · intro ht
        exact ht.2 ⟨t.2, rfl⟩
    exact not_congr hiff
  rw [heq]
  exact finiteHomology_subcomplexComplement k L A hdown

lemma finiteHomology_triangulatedDifference (k : Type) [Field k] [Finite k] {n : ℕ}
    (𝒞 : Set (Set (Fin n → ℝ))) (K B : Set (Fin n → ℝ))
    (htri : Triangulates 𝒞 K) (hB : IsClosed B)
    (hBc : ∀ C ∈ 𝒞, (C ∩ B).Nonempty → C ⊆ B) :
    HasFiniteHomology k (TopCat.of ↥(K \ B)) := by
  classical
  obtain ⟨L, h, hh, hi, himage, hcompat⟩ := htri
  have hK (t : L.real) : h t.1 ∈ K := himage ▸ mem_image_of_mem h t.2
  let e0 : L.real ≃ K := Equiv.ofBijective (fun t ↦ (⟨h t.1, hK t⟩ : K)) (by
    constructor
    · intro x y he
      exact Subtype.ext (hi x.2 y.2 (congrArg Subtype.val he))
    · intro y
      have hy : y.1 ∈ h '' L.real := by rw [himage]; exact y.2
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  have : CompactSpace L.real := isCompact_iff_compactSpace.mp L.isCompact_real
  let e : L.real ≃ₜ K := Continuous.homeoOfEquivCompactToT2
    (f := e0) (hh.domRestrict.subtype_mk _)
  let D : Set (L.V → ℝ) := L.real ∩ h ⁻¹' B
  have hD : IsClosed D := hh.preimage_isClosed_of_isClosed L.isCompact_real.isClosed hB
  have hface : ∀ σ ∈ L.faces, (L.openSimplex σ ∩ D).Nonempty → L.openSimplex σ ⊆ D := by
    intro σ hσ ⟨x, hx, hxD⟩
    obtain ⟨C, hC, hsub⟩ := hcompat σ hσ
    have hCB := hBc C hC ⟨h x, hsub (mem_image_of_mem h hx), hxD.2⟩
    intro y hy
    exact ⟨hy.1, hCB (hsub (mem_image_of_mem h hy))⟩
  let e' : ↥{t : L.real | t.1 ∉ D} ≃ₜ ↥(K \ B) :=
    { toFun := fun t ↦ ⟨e t.1, (e t.1).2, fun hb ↦ t.2 ⟨t.1.2, hb⟩⟩
      invFun := fun z ↦ ⟨e.symm ⟨z.1, z.2.1⟩, fun hd ↦ z.2.2 (by
        have he : h (e.symm ⟨z.1, z.2.1⟩).1 = z.1 := congrArg Subtype.val
          (e.apply_symm_apply ⟨z.1, z.2.1⟩)
        have hb : h (e.symm ⟨z.1, z.2.1⟩).1 ∈ B := hd.2
        rwa [he] at hb)⟩
      left_inv := fun t ↦ Subtype.ext (e.symm_apply_apply t.1)
      right_inv := by
        intro z
        apply Subtype.ext
        change (e (e.symm ⟨z.1, z.2.1⟩)).1 = z.1
        exact congrArg Subtype.val (e.apply_symm_apply ⟨z.1, z.2.1⟩)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact finiteHomology_of_homeomorph k e'.symm (finiteHomology_closedFaceComplement k L D hD hface)

end StableAdams.AnalyticFiniteHomology
