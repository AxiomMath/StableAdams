module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.L2Estimate.WeylLemma
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.BumpFunction
import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.Separation.SheetCutoff
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Symmetric functions of a function on a finite covering

For `q : X → Ω` a covering with finite fibres and `σ : X → ℂ`:

* `fibre_eq_image`: near `w`, the fibre over `z'` is the image of the fibre over `w` under
  `x ↦ sec x z'`;
* `esymmZ σ k z = e_k (σ (q⁻¹ z))`: the elementary symmetric functions of the values of `σ` on the
  fibres;
* `differentiableOn_esymmZ`: for `σ` holomorphic on every sheet, `esymmZ σ k` is holomorphic on `Ω`;
* `norm_esymmZ_le`: `|e_k| ≤ card(powersetCard k) · M^k` when `|σ| ≤ M` on the fibre.
-/

noncomputable section

open Set Filter Topology Function Metric

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {Ω : Set (Fin n → ℂ)}
  {q : X → Ω} (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (hfin : ∀ w, (q ⁻¹' {w}).Finite)

open Classical in
include hq in
/-- **Fibres near `w` are images of the fibre over `w`.** -/
lemma fibre_eq_image (w : Ω) [Nonempty (q ⁻¹' {w})] {z : Fin n → ℂ} (hz : z ∈ secDom hq w)
    (hzΩ : z ∈ Ω) :
    (hfin ⟨z, hzΩ⟩).toFinset = (hfin w).toFinset.image fun x => sec hq x z := by
  classical
  ext y
  simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_image]
  constructor
  · intro hy
    set e := trivB hq w
    obtain ⟨z', hz', rfl⟩ := hz
    have hyq : q y = z' := by rw [hy]
    have hys : y ∈ e.source := e.mem_source.2 (hyq ▸ hz')
    refine ⟨(e y).2.1, (e y).2.2, ?_⟩
    rw [sec_eq_secB hq (e y).2.2, secB_of_mem hq w _ z'.2]
    change e.toPartialEquiv.symm (z', (e y).2) = y
    have := e.symm_apply_mk_proj hys
    rwa [hyq] at this
  · rintro ⟨x, hx, rfl⟩
    apply Subtype.ext
    have hxz : z ∈ secDomX hq x := by rw [← secDom_eq_secDomX hq hx]; exact hz
    exact q_sec_of_mem hq hxz

include hq in
lemma fibre_val_eq_map (w : Ω) [Nonempty (q ⁻¹' {w})] {z : Fin n → ℂ} (hz : z ∈ secDom hq w)
    (hzΩ : z ∈ Ω) :
    (hfin ⟨z, hzΩ⟩).toFinset.val = (hfin w).toFinset.val.map fun x => sec hq x z := by
  classical
  rw [fibre_eq_image hq hfin w hz hzΩ, Finset.image_val_of_injOn]
  intro x hx x' hx' h
  beta_reduce at h
  have hx1 : q x = w := by simpa using hx
  have hx2 : q x' = w := by simpa using hx'
  rw [sec_eq_secB hq hx1, sec_eq_secB hq hx2] at h
  have := secB_index_inj hq w hz h
  exact congrArg Subtype.val this

open Classical in
/-- The elementary symmetric functions of `σ` on the fibres. -/
def esymmZ (σ : X → ℂ) (k : ℕ) (z : Fin n → ℂ) : ℂ :=
  if hz : z ∈ Ω then ((hfin ⟨z, hz⟩).toFinset.val.map σ).esymm k else 0

lemma esymmZ_of_mem (σ : X → ℂ) (k : ℕ) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    esymmZ hfin σ k z = ((hfin ⟨z, hz⟩).toFinset.val.map σ).esymm k := by
  simp [esymmZ, hz]

include hq in
/-- **The local formula for the symmetric functions.** -/
lemma esymmZ_eq_sum (w : Ω) [Nonempty (q ⁻¹' {w})] (σ : X → ℂ) (k : ℕ) {z : Fin n → ℂ}
    (hz : z ∈ secDom hq w) :
    esymmZ hfin σ k z = ∑ t ∈ (hfin w).toFinset.powersetCard k, ∏ x ∈ t, σ (sec hq x z) := by
  classical
  have hzΩ : z ∈ Ω := secDom_subset hq w hz
  rw [esymmZ_of_mem hfin σ k hzΩ, fibre_val_eq_map hq hfin w hz hzΩ, Multiset.map_map]
  exact Finset.esymm_map_val _ _ _

include hΩ hq in
/-- **The symmetric functions are holomorphic.** -/
theorem differentiableOn_esymmZ (hsurj : Surjective q) {σ : X → ℂ} (hσ : HoloX hq σ) (k : ℕ) :
    DifferentiableOn ℂ (esymmZ hfin σ k) Ω := by
  classical
  intro z hz
  set w : Ω := ⟨z, hz⟩
  haveI : Nonempty (q ⁻¹' {w}) := nonempty_fibre hsurj w
  have hzw : z ∈ secDom hq w := mem_secDom hq w
  have hev : esymmZ hfin σ k =ᶠ[𝓝 z] fun z' =>
      ∑ t ∈ (hfin w).toFinset.powersetCard k, ∏ x ∈ t, σ (sec hq x z') := by
    filter_upwards [(isOpen_secDom hΩ hq w).mem_nhds hzw] with z' hz'
    exact esymmZ_eq_sum hq hfin w σ k hz'
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
  refine DifferentiableAt.fun_sum fun t ht => ?_
  have hd : ∀ x ∈ t, DifferentiableAt ℂ (fun z' => σ (sec hq x z')) z := by
    intro x hx
    have hxt : x ∈ (hfin w).toFinset := (Finset.mem_powersetCard.1 ht).1 hx
    have hxw : q x = w := by simpa using hxt
    have hzx : z ∈ secDomX hq x := by rw [← secDom_eq_secDomX hq hxw]; exact hzw
    exact (hσ x).differentiableAt ((isOpen_secDomX hΩ hq x).mem_nhds hzx)
  exact (HasFDerivAt.finsetProd (u := t) (g := fun x z' => σ (sec hq x z'))
    fun x hx => (hd x hx).hasFDerivAt).differentiableAt

/-- **Bounds for the symmetric functions.** -/
lemma norm_esymmZ_le (σ : X → ℂ) (k : ℕ) {z : Fin n → ℂ} (hz : z ∈ Ω) {M : ℝ}
    (hM : ∀ x : X, (q x : Fin n → ℂ) = z → ‖σ x‖ ≤ M) :
    ‖esymmZ hfin σ k z‖ ≤ ((hfin ⟨z, hz⟩).toFinset.card.choose k : ℝ) * M ^ k := by
  classical
  rw [esymmZ_of_mem hfin σ k hz, Finset.esymm_map_val]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ t ∈ (hfin ⟨z, hz⟩).toFinset.powersetCard k, ‖∏ x ∈ t, σ x‖ ≤ M ^ k := by
    intro t ht
    obtain ⟨hts, htk⟩ := Finset.mem_powersetCard.1 ht
    rw [norm_prod, ← htk, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun x _ => norm_nonneg _) fun x hx => hM x ?_
    have := hts hx
    simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at this
    rw [this]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end RDom

end StableAdams.EtaleHomotopyType
