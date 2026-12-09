module

public import StableAdams.Topology.Covering.ContractibleFactor
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberTrivialization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FiberDensity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre coordinate is a covering off the branch values

* **`isCoveringMap_fib0`**: the fibre `Fib0 p w₀` of a covering `p : E → W × F` over `w₀` covers `F` (the reference
  fibre of `coverTriv`);
* `fibreCompHomeo`: the covering part of the fibre over `v₀` is homeomorphic to `F₀` through `Ψ (v₀, ·)`;
* **`isCoveringMapOn_fibreCoord`**: if `κ₀ : F₀ → ℂ ∖ Bs` is a covering, the fibre coordinate is a covering over
  `Bsᶜ`;
* **`full_fibre_triv''`**: `full_fibre_triv'` with this covering hypothesis on `κ₀` in place of the one on the
  fibre.
-/

noncomputable section

open Set Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

section fib0

variable {E W F : Type*} [TopologicalSpace E] [TopologicalSpace W] [TopologicalSpace F] {p : E → W × F}

/-- **The fibre of a covering of a product covers the second factor.** -/
theorem isCoveringMap_fib0 (cov : IsCoveringMap p) (w₀ : W) :
    IsCoveringMap (fun e : Fib0 p w₀ => (p e.1).2) := by
  let t : Set (W × F) := {q | q.1 = w₀}
  let h : t ≃ₜ F :=
    { toFun := fun q => q.1.2
      invFun := fun z => ⟨(w₀, z), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact (cov.restrictPreimage t).homeomorph_comp h

end fib0

variable {X N F₀ : Type} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace F₀]

section homeo

variable {Pr : X → N × ℂ} {Bs : Set ℂ} (Ψ : N × F₀ ≃ₜ (Pr ⁻¹' {p | p.2 ∉ Bs})) {κ₀ : F₀ → ℂ}
  (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2)) (v₀ : N)

/-- The fibre-coordinate of a covering point of the fibre. -/
def fcFwd (y : fibreCoord Pr v₀ ⁻¹' Bsᶜ) : F₀ := (Ψ.symm ⟨y.1.1, y.2⟩).2

include hΨ in
lemma fcBwd_mem (f : F₀) : (Pr (Ψ (v₀, f) : X)).1 = v₀ := by rw [hΨ]

/-- The transported fibre point. -/
def fcBwd (f : F₀) : fibreCoord Pr v₀ ⁻¹' Bsᶜ :=
  ⟨⟨Ψ (v₀, f), fcBwd_mem Ψ hΨ v₀ f⟩, by
    simp only [mem_preimage, fibreCoord]
    exact (Ψ (v₀, f)).2⟩

include hΨ in
lemma fcFwd_fst (y : fibreCoord Pr v₀ ⁻¹' Bsᶜ) : (Ψ.symm ⟨y.1.1, y.2⟩).1 = v₀ := by
  have := congrArg Prod.fst (hΨ (Ψ.symm ⟨y.1.1, y.2⟩))
  rw [Ψ.apply_symm_apply] at this
  exact this.symm.trans y.1.2

lemma fc_left (y : fibreCoord Pr v₀ ⁻¹' Bsᶜ) : fcBwd Ψ hΨ v₀ (fcFwd Ψ v₀ y) = y := by
  have h2 : ((v₀, (Ψ.symm ⟨y.1.1, y.2⟩).2) : N × F₀) = Ψ.symm ⟨y.1.1, y.2⟩ :=
    Prod.ext (fcFwd_fst Ψ hΨ v₀ y).symm rfl
  apply Subtype.ext; apply Subtype.ext
  show (Ψ (v₀, (Ψ.symm ⟨y.1.1, y.2⟩).2) : X) = y.1.1
  rw [h2, Ψ.apply_symm_apply]

lemma fc_right (f : F₀) : fcFwd Ψ v₀ (fcBwd Ψ hΨ v₀ f) = f := by
  show (Ψ.symm (Ψ (v₀, f))).2 = f
  rw [Ψ.symm_apply_apply]

/-- **The covering part of the fibre over `v₀` is `F₀`.** -/
def fibreCompHomeo : (fibreCoord Pr v₀ ⁻¹' Bsᶜ) ≃ₜ F₀ where
  toFun := fcFwd Ψ v₀
  invFun := fcBwd Ψ hΨ v₀
  left_inv := fc_left Ψ hΨ v₀
  right_inv := fc_right Ψ hΨ v₀
  continuous_toFun := continuous_snd.comp (Ψ.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  continuous_invFun := ((continuous_subtype_val.comp (Ψ.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _).subtype_mk _

end homeo

/-- **The fibre coordinate is a covering off `Bs`.** -/
theorem isCoveringMapOn_fibreCoord {Pr : X → N × ℂ} (hPr : Continuous Pr) {Bs : Set ℂ} (hBs : IsClosed Bs)
    (Ψ : N × F₀ ≃ₜ (Pr ⁻¹' {p | p.2 ∉ Bs})) {κ₀ : F₀ → ℂ} (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2)) (v₀ : N)
    (hκ₀ : ∀ f, κ₀ f ∉ Bs) (hκcov : IsCoveringMap fun f => (⟨κ₀ f, hκ₀ f⟩ : (Bsᶜ : Set ℂ))) :
    IsCoveringMapOn (fibreCoord Pr v₀) Bsᶜ := by
  have hκc : Continuous (fibreCoord Pr v₀) := continuous_snd.comp (hPr.comp continuous_subtype_val)
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hBs.isOpen_compl
    (hBs.isOpen_compl.preimage hκc) ?_
  have := hκcov.comp_homeomorph (fibreCompHomeo Ψ hΨ v₀)
  convert this using 1
  funext y
  apply Subtype.ext
  show (Pr y.1.1).2 = κ₀ (Ψ.symm ⟨y.1.1, y.2⟩).2
  have := congrArg Prod.snd (hΨ (Ψ.symm ⟨y.1.1, y.2⟩))
  rw [Ψ.apply_symm_apply] at this
  exact this

/-- **The full-fibre trivialization from a covering reference fibre.** -/
theorem full_fibre_triv'' [T2Space X] [RegularSpace X] [T2Space N] [RegularSpace N] [Nonempty F₀]
    {Pr : X → N × ℂ} (hPr : Continuous Pr) (hcl : IsClosedMap Pr) (hfin : ∀ z, (Pr ⁻¹' {z}).Finite)
    {Bs : Set ℂ} (hBs : Bs.Finite) (Ψ : N × F₀ ≃ₜ (Pr ⁻¹' {p | p.2 ∉ Bs})) {κ₀ : F₀ → ℂ}
    (hΨ : ∀ y, Pr (Ψ y) = (y.1, κ₀ y.2)) (hOd : Dense (Pr ⁻¹' {p | p.2 ∉ Bs}))
    (hub : ∀ x ∉ Pr ⁻¹' {p | p.2 ∉ Bs}, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Pr ⁻¹' {p | p.2 ∉ Bs}))
    (hlpc : ∀ v : N, ∀ S ∈ 𝓝 v, ∃ N' ∈ 𝓝 v, N' ⊆ S ∧ IsPathConnected N') (v₀ : N)
    (hκ₀ : ∀ f, κ₀ f ∉ Bs) (hκcov : IsCoveringMap fun f => (⟨κ₀ f, hκ₀ f⟩ : (Bsᶜ : Set ℂ))) :
    ∃ e : X ≃ₜ N × fibreAt Pr v₀, ∀ x, ((e x).1, fibreCoord Pr v₀ (e x).2) = Pr x :=
  full_fibre_triv' hPr hcl hfin hBs Ψ hΨ hOd hub hlpc v₀
    (isCoveringMapOn_fibreCoord hPr hBs.isClosed Ψ hΨ v₀ hκ₀ hκcov)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
