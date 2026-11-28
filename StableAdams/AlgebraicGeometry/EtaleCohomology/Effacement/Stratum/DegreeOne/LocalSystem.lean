/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Germ bijectivity on a preconnected open from bijectivity on classes

`germ_bijective_of_comp_connected`: let `V` be a preconnected open and `φ : S →+ F(V)` a map of
groups such that `c ↦ germ_y (φ c)` is bijective at every `y ∈ V`. Then every germ map `F(V) ⟶ F_y`
is bijective. The proof shows that the locus where a section's germ vanishes is clopen in `V`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial
 StableAdams.EtaleHomotopyType.FiniteAnalytic
 AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {Y : TopCat.{0}} (F : OSh Y)

/-- **Germ bijectivity on a connected open from bijectivity on a group of classes at every point.** -/
theorem germ_bijective_of_comp_connected (V : Opens Y) [PreconnectedSpace (V : Set Y)] {S : Type}
    [AddCommGroup S] (φ : S →+ F.obj.obj (op V))
    (hφ : ∀ y (hy : y ∈ V), Function.Bijective (fun c => TopCat.Presheaf.germ F.obj V y hy (φ c)))
    (y : Y) (hy : y ∈ V) : Function.Bijective (TopCat.Presheaf.germ F.obj V y hy) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro r hr
    let T : Set (V : Set Y) := {v | TopCat.Presheaf.germ F.obj V v.1 v.2 r = 0}
    have hTo : IsOpen T := by
      rw [isOpen_iff_forall_mem_open]
      intro v hv
      have hv' : TopCat.Presheaf.germ F.obj V v.1 v.2 r = TopCat.Presheaf.germ F.obj V v.1 v.2 0 := by
        rw [map_zero]; exact hv
      obtain ⟨W, hvW, i, j, e⟩ := TopCat.Presheaf.germ_eq F.obj v.1 v.2 v.2 r 0 hv'
      refine ⟨Subtype.val ⁻¹' (W : Set Y), fun v' hv'' => ?_, W.isOpen.preimage continuous_subtype_val, hvW⟩
      change TopCat.Presheaf.germ F.obj V v'.1 v'.2 r = 0
      rw [← TopCat.Presheaf.germ_res_apply F.obj i v'.1 hv'', e, map_zero, map_zero]
    have hTc : IsOpen Tᶜ := by
      rw [isOpen_iff_forall_mem_open]
      intro v hv
      obtain ⟨c, hc⟩ := (hφ v.1 v.2).2 (TopCat.Presheaf.germ F.obj V v.1 v.2 r)
      obtain ⟨W, hvW, i, j, e⟩ := TopCat.Presheaf.germ_eq F.obj v.1 v.2 v.2 (φ c) r hc
      refine ⟨Subtype.val ⁻¹' (W : Set Y), fun v' hv'' hT' => ?_, W.isOpen.preimage continuous_subtype_val, hvW⟩
      have h1 : TopCat.Presheaf.germ F.obj V v'.1 v'.2 (φ c) = TopCat.Presheaf.germ F.obj V v'.1 v'.2 r := by
        rw [← TopCat.Presheaf.germ_res_apply F.obj i v'.1 hv'', ← TopCat.Presheaf.germ_res_apply F.obj j v'.1 hv'',
          e]
      have hc0 : c = 0 := (hφ v'.1 v'.2).1 (show TopCat.Presheaf.germ F.obj V v'.1 v'.2 (φ c) =
          TopCat.Presheaf.germ F.obj V v'.1 v'.2 (φ 0) by
        rw [h1, map_zero, map_zero]; exact hT')
      apply hv
      change TopCat.Presheaf.germ F.obj V v.1 v.2 r = 0
      rw [← hc]
      change TopCat.Presheaf.germ F.obj V v.1 v.2 (φ c) = 0
      rw [hc0, map_zero, map_zero]
    have hcl : IsClopen T := ⟨isOpen_compl_iff.1 hTc, hTo⟩
    have hyT : (⟨y, hy⟩ : (V : Set Y)) ∈ T := hr
    have hTu : T = Set.univ := (isClopen_iff.1 hcl).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨_, hyT⟩)
    apply TopCat.Presheaf.section_ext F V r 0
    intro x hx
    rw [map_zero]
    have : (⟨x, hx⟩ : (V : Set Y)) ∈ T := hTu ▸ Set.mem_univ _
    exact this
  · intro t
    obtain ⟨c, hc⟩ := (hφ y hy).2 t
    exact ⟨φ c, hc⟩

end generic

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

variable {k G' δ}

variable (k G' δ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
