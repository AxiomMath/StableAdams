module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.LocallyContractibleBase
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.StraightenedTrivialization
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.IdentificationPattern
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.QuotientTrivialization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local triviality of the base projection of a finite quotient

The non-normal dévissage: the points of a reduced surface are a finite quotient of the points of its
normalization, which is locally trivial over the base with full fibres (`local_full_triv_κ`).

Let `π̃ : X̃ → V × ℂ` satisfy the hypotheses of `local_full_triv_κ` (closed, finite fibres, covering off a finite covering
multisection `D`, dense covering part, unibranch), `ρ : X̃ → X` a continuous closed surjection with finite fibres
and `q : X → V × ℂ` with `q ∘ ρ = π̃`. Suppose `ρ` identifies distinct points only over `D` and points of `X` over
`D` are locally separated by their base coordinate. Then **`quotient_local_triv`**: `x ↦ (q x).1` is locally
trivial on `X`: every `v₀` has an open neighbourhood `N` with `{x | (q x).1 ∈ N} ≃ₜ N × Y` over `N`.
-/

noncomputable section

open Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {V Xt X : Type} [TopologicalSpace V] [T2Space V] [RegularSpace V] [LocallyConnectedSpace V]
  [TopologicalSpace Xt] [T2Space Xt] [RegularSpace Xt] [TopologicalSpace X] [T2Space X]

set_option maxHeartbeats 1600000 in
/-- **Local triviality of a finite quotient of a full-fibre fibration.** -/
theorem quotient_local_triv (D : Set (V × ℂ)) (πt : Xt → V × ℂ) (hπc : Continuous πt) (hcl : IsClosedMap πt)
    (hfinπ : ∀ z, (πt ⁻¹' {z}).Finite) (hV : LocContr V)
    (hlpc : ∀ v : V, ∀ S ∈ 𝓝 v, ∃ N' ∈ 𝓝 v, N' ⊆ S ∧ IsPathConnected N')
    (hcov : IsCoveringMap (fun x : D => x.1.1)) (hfin : ∀ v : V, ((fun x : D => x.1.1) ⁻¹' {v}).Finite)
    (hπ : IsCoveringMapOn πt Dᶜ) (hd : Dense (πt ⁻¹' Dᶜ))
    (hub : ∀ x ∉ πt ⁻¹' Dᶜ, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W ∩ πt ⁻¹' Dᶜ))
    (ρ : Xt → X) (hρc : Continuous ρ) (hρcl : IsClosedMap ρ) (hρs : Function.Surjective ρ)
    (hρf : ∀ y, (ρ ⁻¹' {y}).Finite) (q : X → V × ℂ) (hqc : Continuous q) (hqρ : ∀ x, q (ρ x) = πt x) (hDc : IsClosed D)
    (hid : ∀ x x', ρ x = ρ x' → πt x ∉ D → x = x')
    (hsep : ∀ x : X, q x ∈ D → ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ y' ∈ W, q y ∈ D → q y' ∈ D →
      (q y).1 = (q y').1 → y = y') (v₀ : V) :
    ∃ (N : Set V) (_ : IsOpen N) (_ : v₀ ∈ N) (Y : Type) (_ : TopologicalSpace Y)
      (e : {x : X // (q x).1 ∈ N} ≃ₜ N × Y), ∀ x, ((e x).1 : V) = (q x.1).1 := by
  classical
  obtain ⟨N, hN, h₀, Θ, Bs, -, hΘ, hΘD, Y, _, et, κ, het⟩ :=
    local_full_triv_κ D πt hπc hcl hfinπ hV hlpc hcov hfin hπ hd hub v₀
  have hbase : ∀ x, ((et x).1 : V) = (πt x.1).1 := fun x => by rw [het x, hΘ]
  -- a connected open neighbourhood
  set N' := connectedComponentIn N v₀
  have hN'o : IsOpen N' := hN.connectedComponentIn
  have hN'N : N' ⊆ N := connectedComponentIn_subset N v₀
  have hv₀ : v₀ ∈ N' := mem_connectedComponentIn h₀
  have : PreconnectedSpace N' := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  refine ⟨N', hN'o, hv₀, ?_⟩
  -- the restricted trivialization upstairs
  let XtN := {x : Xt // (πt x).1 ∈ N'}
  let toN : N' → N := fun n => ⟨n.1, hN'N n.2⟩
  let fwd : N' × Y → XtN := fun z => ⟨(et.symm (toN z.1, z.2)).1, by
    have := hbase (et.symm (toN z.1, z.2))
    rw [Homeomorph.apply_symm_apply] at this
    rw [← this]; exact z.1.2⟩
  let bwd : XtN → N' × Y := fun x => (⟨(et ⟨x.1, hN'N x.2⟩).1.1, by rw [hbase]; exact x.2⟩,
    (et ⟨x.1, hN'N x.2⟩).2)
  have hfb : ∀ x, fwd (bwd x) = x := fun x => by
    apply Subtype.ext
    show (et.symm (toN (bwd x).1, (bwd x).2)).1 = x.1
    have : (toN (bwd x).1, (bwd x).2) = et ⟨x.1, hN'N x.2⟩ := Prod.ext (Subtype.ext rfl) rfl
    rw [this, Homeomorph.symm_apply_apply]
  have hbf : ∀ z, bwd (fwd z) = z := fun z => by
    have h1 : (⟨(fwd z).1, hN'N (fwd z).2⟩ : {x : Xt // (πt x).1 ∈ N}) = et.symm (toN z.1, z.2) :=
      Subtype.ext rfl
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((et ⟨(fwd z).1, hN'N (fwd z).2⟩).1 : V) = z.1.1
      rw [h1, Homeomorph.apply_symm_apply]
    · show (et ⟨(fwd z).1, hN'N (fwd z).2⟩).2 = z.2
      rw [h1, Homeomorph.apply_symm_apply]
  have htoN : Continuous toN := continuous_subtype_val.subtype_mk (fun n : N' => hN'N n.2)
  have hfc : Continuous fwd :=
    (continuous_subtype_val.comp (et.symm.continuous.comp
      ((htoN.comp continuous_fst).prodMk continuous_snd))).subtype_mk _
  have hbc : Continuous bwd := by
    have hc : Continuous fun x : XtN => et ⟨x.1, hN'N x.2⟩ :=
      et.continuous.comp ((continuous_subtype_val).subtype_mk _)
    exact ((continuous_subtype_val.comp (continuous_fst.comp hc)).subtype_mk _).prodMk
      (continuous_snd.comp hc)
  let Ψ : N' × Y ≃ₜ XtN := ⟨⟨fwd, bwd, hbf, hfb⟩, hfc, hbc⟩
  have hΨ : ∀ z, πt (Ψ z).1 = (Θ (toN z.1, κ z.2)).1 := fun z => by
    have := het (et.symm (toN z.1, z.2))
    rw [Homeomorph.apply_symm_apply] at this
    exact this
  -- the restricted quotient map
  let XN := {x : X // (q x).1 ∈ N'}
  let ρN : XtN → XN := fun x => ⟨ρ x.1, by rw [hqρ]; exact x.2⟩
  have hρNc : Continuous ρN := (hρc.comp continuous_subtype_val).subtype_mk _
  have hρNcl : IsClosedMap ρN := by
    have hto : ∀ x : XtN, x.1 ∈ ρ ⁻¹' {x : X | (q x).1 ∈ N'} := fun x => by
      show (q (ρ x.1)).1 ∈ N'; rw [hqρ]; exact x.2
    have hinv : ∀ x : ρ ⁻¹' {x : X | (q x).1 ∈ N'}, (πt x.1).1 ∈ N' := fun x => by
      have : (q (ρ x.1)).1 ∈ N' := x.2; rwa [hqρ] at this
    let iso : XtN ≃ₜ ρ ⁻¹' {x : X | (q x).1 ∈ N'} :=
      { toFun := fun x => ⟨x.1, hto x⟩
        invFun := fun x => ⟨x.1, hinv x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk hto
        continuous_invFun := continuous_subtype_val.subtype_mk hinv }
    exact (hρcl.restrictPreimage {x : X | (q x).1 ∈ N'}).comp iso.isClosedMap
  have hρNs : Function.Surjective ρN := fun y => by
    obtain ⟨x, hx⟩ := hρs y.1
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    rw [← hqρ, hx]; exact y.2
  have hρNf : ∀ y, (ρN ⁻¹' {y}).Finite := fun y =>
    ((hρf y.1).preimage Subtype.val_injective.injOn).subset fun x hx => by
      show ρ x.1 = y.1
      exact congrArg Subtype.val (hx : ρN x = y)
  let p : XN → N' := fun x => ⟨(q x.1).1, x.2⟩
  have hpΨ : ∀ z, p (ρN (Ψ z)) = z.1 := fun z => by
    apply Subtype.ext
    show (q (ρ (Ψ z).1)).1 = z.1.1
    rw [hqρ, hΨ, hΘ]
  -- the identification pattern is constant
  have hκD : ∀ z, πt (Ψ z).1 ∈ D ↔ κ z.2 ∈ Bs := fun z => by rw [hΨ, hΘD]
  have hidN : ∀ n a a', ρN (Ψ (n, a)) = ρN (Ψ (n, a')) → κ a ∉ Bs → a = a' := by
    intro n a a' h hκ
    have h1 : (Ψ (n, a)).1 = (Ψ (n, a')).1 :=
      hid _ _ (congrArg Subtype.val h) (fun hD => hκ ((hκD (n, a)).1 hD))
    have := Ψ.injective (Subtype.ext h1)
    exact congrArg Prod.snd this
  have hsepN : ∀ x : XN, ∃ W ∈ 𝓝 x, ∀ n a n' a', κ a ∈ Bs → κ a' ∈ Bs → ρN (Ψ (n, a)) ∈ W →
      ρN (Ψ (n', a')) ∈ W → n = n' → ρN (Ψ (n, a)) = ρN (Ψ (n', a')) := by
    intro x
    by_cases hx : q x.1 ∈ D
    · obtain ⟨W, hW, hWs⟩ := hsep x.1 hx
      refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, ?_⟩
      intro n a n' a' ha ha' hw hw' hnn
      apply Subtype.ext
      refine hWs _ hw _ hw' ?_ ?_ ?_
      · show q (ρ (Ψ (n, a)).1) ∈ D; rw [hqρ]; exact (hκD (n, a)).2 ha
      · show q (ρ (Ψ (n', a')).1) ∈ D; rw [hqρ]; exact (hκD (n', a')).2 ha'
      · show (q (ρ (Ψ (n, a)).1)).1 = (q (ρ (Ψ (n', a')).1)).1
        rw [hqρ, hqρ, hΨ, hΨ, hΘ, hΘ, hnn]
    · refine ⟨Subtype.val ⁻¹' (q ⁻¹' Dᶜ), ?_, ?_⟩
      · exact continuous_subtype_val.continuousAt.preimage_mem_nhds
          ((hDc.isOpen_compl.preimage hqc).mem_nhds hx)
      · intro n a n' a' ha _ hw _ _
        exact absurd (show q (ρ (Ψ (n, a)).1) ∈ D by rw [hqρ]; exact (hκD (n, a)).2 ha) hw
  have hpat := pattern_const ρN hρNc Ψ κ Bs hidN hsepN
  obtain ⟨e, he⟩ := quotient_triv ρN hρNc hρNcl hρNs hρNf p Ψ hpΨ hpat ⟨v₀, hv₀⟩
  exact ⟨_, inferInstance, e, fun x => congrArg Subtype.val (he x)⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
