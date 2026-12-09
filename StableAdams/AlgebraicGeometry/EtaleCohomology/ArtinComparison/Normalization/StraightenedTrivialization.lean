module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.LocallyContractibleBase
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.FiberCoordinateCovering
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberLocalTriviality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full-fibre trivializations with the straightened base and fibre coordinate

The non-normal dévissage needs to know where a trivialization sends the points over the branch multisection.

* **`local_full_triv_κ`**: let `π : X → V × ℂ` be a continuous closed map with finite fibres from a
  regular Hausdorff space, a covering off a finite covering multisection `D`, with `π⁻¹(Dᶜ)` dense
  and `X` unibranch off `π⁻¹(Dᶜ)`, over a locally contractible, locally path-connected regular
  Hausdorff base. Then every `v₀` has an open neighbourhood `N` with a homeomorphism
  `e : {x | (π x).1 ∈ N} ≃ₜ N × Y`, a base homeomorphism `Θ : N × ℂ ≃ₜ {p | p.1 ∈ N}`
  straightening the multisection `D` to `N × Bs` (`Bs` finite), and a fibre coordinate `κY` on the
  model fibre `Y` with `π x = Θ ((e x).1, κY (e x).2)`.
-/

noncomputable section

open unitInterval Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {V X : Type} [TopologicalSpace V] [T2Space V] [RegularSpace V] [TopologicalSpace X] [T2Space X]
  [RegularSpace X]

set_option maxHeartbeats 3200000 in
/-- **Full-fibre local triviality, with the straightening and the fibre coordinate.** -/
theorem local_full_triv_κ (D : Set (V × ℂ)) (π : X → V × ℂ) (hπc : Continuous π) (hcl : IsClosedMap π)
    (hfinπ : ∀ z, (π ⁻¹' {z}).Finite) (hV : LocContr V)
    (hlpc : ∀ v : V, ∀ S ∈ 𝓝 v, ∃ N' ∈ 𝓝 v, N' ⊆ S ∧ IsPathConnected N')
    (hcov : IsCoveringMap (fun x : D => x.1.1)) (hfin : ∀ v : V, ((fun x : D => x.1.1) ⁻¹' {v}).Finite)
    (hπ : IsCoveringMapOn π Dᶜ) (hd : Dense (π ⁻¹' Dᶜ))
    (hub : ∀ x ∉ π ⁻¹' Dᶜ, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W ∩ π ⁻¹' Dᶜ)) (v₀ : V) :
    ∃ (N : Set V) (_ : IsOpen N) (_ : v₀ ∈ N) (Θ : N × ℂ ≃ₜ {p : V × ℂ // p.1 ∈ N}) (Bs : Set ℂ)
      (_ : Bs.Finite), (∀ x, (Θ x).1.1 = x.1.1) ∧ (∀ x, (Θ x).1 ∈ D ↔ x.2 ∈ Bs) ∧
      ∃ (Y : Type) (_ : TopologicalSpace Y) (e : {x : X // (π x).1 ∈ N} ≃ₜ N × Y) (κY : Y → ℂ),
        ∀ x, π x.1 = (Θ ((e x).1, κY (e x).2)).1 := by
  classical
  obtain ⟨N, hN, h₀, c, -, -, n, b, Θ, hΘ, hΘD, F₀, _, Ψ, κ, hΨ, hκ, hκcov⟩ :=
    elemFib_triv_cov D π hV hcov hfin hπ v₀
  refine ⟨N, hN, h₀, Θ, Set.range b, Set.finite_range b, hΘ, fun x => by
    rw [hΘD]; exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩, ?_⟩
  set XN := {x : X // (π x).1 ∈ N}
  by_cases hF : Nonempty F₀
  swap
  · -- no covering points over `N`: the part of `X` over `N` is empty
    have hemp : IsEmpty XN := by
      refine ⟨fun x => ?_⟩
      have hxN : π ⁻¹' {p | p.1 ∈ N} ∈ 𝓝 x.1 := (hN.preimage (continuous_fst.comp hπc)).mem_nhds x.2
      obtain ⟨y, hyN, hyD⟩ := mem_closure_iff_nhds.1 (hd.closure_eq ▸ Set.mem_univ x.1) _ hxN
      obtain ⟨z, -⟩ := Ψ.surjective ⟨y, hyN, hyD⟩
      exact hF ⟨z.2⟩
    let eE : XN ≃ₜ N × Empty :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        continuous_toFun := continuous_def.2 fun s _ => by
          rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty
        continuous_invFun := continuous_def.2 fun s _ => by
          rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty }
    exact ⟨Empty, inferInstance, eE, Empty.elim, fun x => (hemp.false x).elim⟩
  -- the map to the strip
  let Pr : XN → N × ℂ := fun x => Θ.symm ⟨π x.1, x.2⟩
  have hPrc : Continuous Pr := Θ.symm.continuous.comp ((hπc.comp continuous_subtype_val).subtype_mk _)
  have hPrcl : IsClosedMap Pr := Θ.symm.isClosedMap.comp (hcl.restrictPreimage {p | p.1 ∈ N})
  have hPrfin : ∀ z, (Pr ⁻¹' {z}).Finite := fun z =>
    ((hfinπ (Θ z).1).preimage Subtype.val_injective.injOn).subset fun x hx => by
      have hx' : Θ.symm ⟨π x.1, x.2⟩ = z := hx
      show π x.1 = (Θ z).1
      rw [← hx', Θ.apply_symm_apply]
  have hΘPr : ∀ x : XN, (Θ (Pr x)).1 = π x.1 := fun x => by
    show (Θ (Θ.symm ⟨π x.1, x.2⟩)).1 = π x.1; rw [Θ.apply_symm_apply]
  have hmemO : ∀ x : XN, x ∈ Pr ⁻¹' {p | p.2 ∉ Set.range b} ↔ π x.1 ∉ D := fun x => by
    have h := hΘD (Pr x)
    rw [hΘPr] at h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_range, not_exists]
    constructor
    · intro hx hD; obtain ⟨i, hi⟩ := h.1 hD; exact hx i hi.symm
    · intro hD i hi; exact hD (h.2 ⟨i, hi.symm⟩)
  -- the trivialization of the covering part
  let toO : (π ⁻¹' compOn D N) → Pr ⁻¹' {p | p.2 ∉ Set.range b} := fun x =>
    ⟨⟨x.1, x.2.1⟩, (hmemO ⟨x.1, x.2.1⟩).2 x.2.2⟩
  let ofO : Pr ⁻¹' {p | p.2 ∉ Set.range b} → (π ⁻¹' compOn D N) := fun x =>
    ⟨x.1.1, x.1.2, (hmemO x.1).1 x.2⟩
  let eO : (π ⁻¹' compOn D N) ≃ₜ Pr ⁻¹' {p | p.2 ∉ Set.range b} :=
    { toFun := toO
      invFun := ofO
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
  let Ψ' := Ψ.trans eO
  have hΨ' : ∀ y, Pr (Ψ' y) = (y.1, κ y.2) := fun y => by
    show Θ.symm ⟨π (Ψ y : X), _⟩ = (y.1, κ y.2)
    rw [Θ.symm_apply_eq]
    apply Subtype.ext
    exact hΨ y
  -- density and unibranchness in the restriction
  have hXNo : IsOpen {x : X | (π x).1 ∈ N} := hN.preimage (continuous_fst.comp hπc)
  have hOd : Dense (Pr ⁻¹' {p | p.2 ∉ Set.range b}) := by
    have : Pr ⁻¹' {p | p.2 ∉ Set.range b} = (Subtype.val : XN → X) ⁻¹' (π ⁻¹' Dᶜ) := by
      ext x; exact hmemO x
    rw [this]; exact hd.preimage hXNo.isOpenMap_subtype_val
  have hubN : ∀ x ∉ Pr ⁻¹' {p | p.2 ∉ Set.range b}, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧
      IsPreconnected (W ∩ Pr ⁻¹' {p | p.2 ∉ Set.range b}) := by
    intro x hx U hU
    have hxD : x.1 ∉ π ⁻¹' Dᶜ := fun h => hx ((hmemO x).2 h)
    obtain ⟨t, ht, htU⟩ := (mem_nhds_induced Subtype.val x U).1 hU
    obtain ⟨W, hW, hWt, hWc⟩ := hub x.1 hxD (t ∩ {x | (π x).1 ∈ N})
      (Filter.inter_mem ht (hXNo.mem_nhds x.2))
    refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW,
      fun y hy => htU (hWt hy).1, ?_⟩
    have himg : (Subtype.val : XN → X) '' (Subtype.val ⁻¹' W ∩ Pr ⁻¹' {p | p.2 ∉ Set.range b}) =
        W ∩ π ⁻¹' Dᶜ := by
      ext y
      constructor
      · rintro ⟨z, ⟨hzW, hzO⟩, rfl⟩; exact ⟨hzW, (hmemO z).1 hzO⟩
      · rintro ⟨hyW, hyD⟩
        exact ⟨⟨y, (hWt hyW).2⟩, ⟨hyW, (hmemO ⟨y, (hWt hyW).2⟩).2 hyD⟩, rfl⟩
    exact ((Topology.IsInducing.subtypeVal (t := {x : X | (π x).1 ∈ N})).isPreconnected_image).1
      (by convert hWc using 1)
  have hlpcN : ∀ v : N, ∀ S ∈ 𝓝 v, ∃ N' ∈ 𝓝 v, N' ⊆ S ∧ IsPathConnected N' := by
    intro v S hS
    obtain ⟨t, ht, htS⟩ := (mem_nhds_subtype _ v S).1 hS
    obtain ⟨N', hN', hN't, hpc⟩ := hlpc v.1 (t ∩ N) (Filter.inter_mem ht (hN.mem_nhds v.2))
    refine ⟨Subtype.val ⁻¹' N', continuous_subtype_val.continuousAt.preimage_mem_nhds hN',
      fun w hw => htS (hN't hw).1, ?_⟩
    have himg : (Subtype.val : N → V) '' (Subtype.val ⁻¹' N') = N' :=
      Set.image_preimage_eq_of_subset fun w hw => ⟨⟨w, (hN't hw).2⟩, rfl⟩
    exact (Topology.IsInducing.subtypeVal.isPathConnected_iff).2 (by rw [himg]; exact hpc)
  obtain ⟨e, he⟩ := full_fibre_triv'' hPrc hPrcl hPrfin (Set.finite_range b) Ψ' hΨ' hOd hubN hlpcN
    ⟨v₀, h₀⟩ hκ hκcov
  refine ⟨fibreAt Pr ⟨v₀, h₀⟩, inferInstance, e, fibreCoord Pr ⟨v₀, h₀⟩, fun x => ?_⟩
  rw [he x, hΘPr]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
