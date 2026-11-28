module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModelPoints
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateIntegral
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Algebraization
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every point of the integral closure comes from the compact model

* `norm_coeff_prod_le_small`: if every `‖aᵢ‖ ≤ ε ≤ 1`, the non-leading coefficients of
  `∏ (X - aᵢ)` are at most `2^{#F} ε`.
* **`surjective_ΨC`**: every `χ : AffPt (Cint S p)` is `ΨC x` for some `x ∈ Ω`. Otherwise let
  `t₀ = χ(t)`. A Lagrange element `c ∈ Cint` has `χ(c) = 1` and vanishes on the finite fibre of `Ω`
  over `t₀`. Its values over `t` near `t₀` are then uniformly small (properness of `q`), so the
  polynomial fibre-characteristic coefficients `Pᵢ` of `c` vanish at `t₀` for `i < d`. Applying `χ` to
  `c^d + ∑ Pᵢ(t) cⁱ = 0` gives `1 = 0`.
-/

noncomputable section

open Set Topology Filter Metric OnePoint Polynomial StableAdams.AlgebraicPermutativeCategories
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- Small roots give small non-leading coefficients. -/
lemma norm_coeff_prod_le_small {ι : Type*} (F : Finset ι) (a : ι → ℂ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ha : ∀ i ∈ F, ‖a i‖ ≤ ε) :
    ∀ k < F.card, ‖(∏ i ∈ F, (X - C (a i))).coeff k‖ ≤ 2 ^ F.card * ε := by
  classical
  induction F using Finset.induction_on with
  | empty => intro k hk; simp at hk
  | insert j F hj ih =>
    intro k hk
    have haF : ∀ i ∈ F, ‖a i‖ ≤ ε := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have haj : ‖a j‖ ≤ ε := ha j (Finset.mem_insert_self j F)
    have hbig : ∀ n, ‖(∏ i ∈ F, (X - C (a i))).coeff n‖ ≤ 2 ^ F.card := by
      intro n
      have := norm_coeff_prod_le F a (le_refl 1) (fun i hi => (haF i hi).trans hε1) n
      simpa using this
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, sub_mul, coeff_sub, coeff_C_mul]
    rw [Finset.card_insert_of_notMem hj] at hk
    have h2 : ‖a j * (∏ i ∈ F, (X - C (a i))).coeff k‖ ≤ ε * 2 ^ F.card := by
      rw [norm_mul]
      exact mul_le_mul haj (hbig k) (norm_nonneg _) hε0
    rcases k with _ | m
    · rw [coeff_X_mul_zero, zero_sub, norm_neg]
      refine h2.trans ?_
      rw [pow_succ]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) F.card]
    · rw [coeff_X_mul]
      have h1 := ih haF m (by omega)
      refine (norm_sub_le _ _).trans ?_
      rw [pow_succ]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) F.card]

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → RS} {ι : E → X}

/-- Polynomials, as elements of `Cint`. -/
lemma mk_polyB_eq (a : ℂ[X]) :
    (⟨polyB S p a, polyB_mem_Cint a⟩ : Cint S p) = Polynomial.aeval (coordC S p) a := by
  apply Subtype.ext
  change polyB S p a = ((Cint S p).val) (Polynomial.aeval (coordC S p) a)
  rw [← Polynomial.aeval_algHom_apply]
  change Polynomial.aeval (coordB S p) a = Polynomial.aeval (polyB S p X) a
  rw [polyB, aeval_X]

variable (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q) (hι : IsOpenEmbedding ι)
  (hqι : ∀ e, q (ι e) = (((p e : ℂ)) : RS))
  (hch : ∀ e y, y ∈ (chartAt ℂ (ι e)).source → q y ∈ range ((↑) : ℂ → RS) ∧
    chartAt ℂ (ι e) y = chart0 (q y))
  (hfib : ∀ y, (q ⁻¹' {y}).Finite) (hrange : range ι = q ⁻¹' (BS S)ᶜ) (hdense : Dense (range ι))
  [CompactSpace X] (hprop : IsProperMap q) (hp : IsCoveringMap p)
  (hpfin : ∀ y, (p ⁻¹' {y}).Finite)

set_option synthInstance.maxHeartbeats 200000 in
include hprop hp hpfin in
/-- **Every point of `Cint` lies on the compact model.** -/
theorem surjective_ΨC : Function.Surjective (ΨC hq hι hqι hch hfib hrange hdense) := by
  classical
  intro χ
  by_contra hcon
  push Not at hcon
  set Ψ := ΨC hq hι hqι hch hfib hrange hdense
  set t₀ := χ (coordC S p)
  -- the fibre of `Ω` over `t₀`
  set Fib : Set (Ωq q) := {x | q x = ((t₀ : ℂ) : RS)}
  have hFib : Fib.Finite := (hfib _).preimage Subtype.val_injective.injOn
  have hsepx : ∀ x : Ωq q, ∃ c : Cint S p, Ψ x c ≠ χ c := by
    intro x
    by_contra h
    push Not at h
    exact hcon x (AlgHom.ext h)
  choose cx hcx using hsepx
  let fac : Ωq q → Cint S p := fun x =>
    (cx x + algebraMap ℂ (Cint S p) (-Ψ x (cx x))) *
      algebraMap ℂ (Cint S p) ((χ (cx x) - Ψ x (cx x))⁻¹)
  let c : Cint S p := ∏ x ∈ hFib.toFinset, fac x
  have hχc : χ c = 1 := by
    simp only [c, map_prod]
    refine Finset.prod_eq_one fun x _ => ?_
    change χ ((cx x + algebraMap ℂ (Cint S p) (-Ψ x (cx x))) *
      algebraMap ℂ (Cint S p) ((χ (cx x) - Ψ x (cx x))⁻¹)) = 1
    rw [map_mul, map_add, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_self_apply, ← sub_eq_add_neg]
    exact mul_inv_cancel₀ (sub_ne_zero.2 (hcx x).symm)
  have hΨc : ∀ x ∈ Fib, Ψ x c = 0 := by
    intro x hx
    simp only [c, map_prod]
    refine Finset.prod_eq_zero (hFib.mem_toFinset.2 hx) ?_
    change Ψ x ((cx x + algebraMap ℂ (Cint S p) (-Ψ x (cx x))) *
      algebraMap ℂ (Cint S p) ((χ (cx x) - Ψ x (cx x))⁻¹)) = 0
    rw [map_mul, map_add, AlgHom.commutes, Algebra.algebraMap_self_apply, add_neg_cancel, zero_mul]
  -- the extension of `c`
  set F := extF ι (((c : Cint S p) : modAlg S p) : E → ℂ)
  have hFc : ContinuousOn F (Ωq q) := continuousOn_extF hq hι hqι hch hfib hrange c
  have hF0 : ∀ y : Ωq q, q y = ((t₀ : ℂ) : RS) → F y = 0 := fun y hy => hΨc y hy
  -- uniform smallness near `t₀`
  have hsmall : ∀ ε > 0, ∃ δ > 0, ∀ e, ‖(p e : ℂ) - t₀‖ < δ →
      ‖(((c : Cint S p) : modAlg S p) : E → ℂ) e‖ < ε := by
    intro ε hε
    set Kc := q ⁻¹' (((↑) : ℂ → RS) '' closedBall t₀ 1)
    have hKc : IsCompact Kc :=
      hprop.isCompact_preimage ((isCompact_closedBall t₀ 1).image continuous_coe)
    have hKΩ : Kc ⊆ Ωq q := by rintro y ⟨z, -, hz⟩; exact ⟨z, hz⟩
    set Bad := Kc ∩ (fun y => ‖F y‖) ⁻¹' Ici ε
    have hBadc : IsCompact Bad := hKc.of_isClosed_subset
      ((hFc.mono hKΩ).norm.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici) inter_subset_left
    have hT := continuousOn_chart0_q hq
    have hTB : IsCompact ((fun y => chart0 (q y)) '' Bad) :=
      hBadc.image_of_continuousOn (hT.mono (inter_subset_left.trans hKΩ))
    have ht₀ : t₀ ∉ (fun y => chart0 (q y)) '' Bad := by
      rintro ⟨y, ⟨hyK, hyε⟩, hyt⟩
      have hyΩ := hKΩ hyK
      have hqy : q y = ((t₀ : ℂ) : RS) := by
        have h' : chart0 (q y) = t₀ := hyt
        obtain ⟨z, hz⟩ := hyΩ
        rw [← hz, chart0_coe] at h'
        rw [← hz, h']
      have := hF0 ⟨y, hyΩ⟩ hqy
      simp only [mem_preimage, mem_Ici] at hyε
      rw [this, norm_zero] at hyε
      exact absurd hyε (not_le.2 hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hTB.isClosed.isOpen_compl t₀ ht₀
    refine ⟨min δ 1, lt_min hδ one_pos, fun e he => ?_⟩
    have heK : ι e ∈ Kc := ⟨(p e : ℂ), by
      rw [mem_closedBall, dist_eq_norm]; exact he.le.trans (min_le_right _ _), (hqι e).symm⟩
    by_contra hle
    push Not at hle
    have hbad : ι e ∈ Bad := ⟨heK, by
      simp only [mem_preimage, mem_Ici, F]
      rw [extF_apply hι]; exact hle⟩
    refine hball (show (p e : ℂ) ∈ ball t₀ δ by
      rw [mem_ball, dist_eq_norm]; exact he.trans_le (min_le_left _ _)) ⟨ι e, hbad, ?_⟩
    show chart0 (q (ι e)) = _
    rw [hqι, chart0_coe]
  -- the polynomial characteristic coefficients
  obtain ⟨d, hd⟩ := card_fibre_const hp hpfin
  have hbS := bddNearS_of_mem_Cint c.2
  choose P hP using fun k =>
    exists_charP_coeff_poly hp hpfin (c : modAlg S p).2.1 (c : modAlg S p).2.2 hbS k
  have hP0 : ∀ k < d, (P k).eval t₀ = 0 := by
    intro k hk
    have hne : (𝓝[(↑S : Set ℂ)ᶜ] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, ((S.finite_toSet).countable.dense_compl ℂ).closure_eq]
      trivial
    refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
    refine le_of_forall_pos_le_add fun η hη => ?_
    rw [zero_add]
    set ε := min 1 (η / 2 ^ d)
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    obtain ⟨δ, hδ, hδc⟩ := hsmall ε hε0
    have hev : ∀ᶠ t in 𝓝[(↑S : Set ℂ)ᶜ] t₀, ‖(P k).eval t‖ ≤ 2 ^ d * ε := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ)]
        with t htS htδ
      have hmem : t ∈ ((↑S : Set ℂ)ᶜ : Set ℂ) := htS
      rw [← hP k t htS, charP, dite_eq_left hmem, ← hd ⟨t, hmem⟩]
      refine norm_coeff_prod_le_small _ _ hε0.le (min_le_left _ _) (fun x hx => ?_) k
        (by rw [hd]; exact hk)
      rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hx
      refine (hδc x ?_).le
      rw [hx]
      simpa [Metric.mem_ball, dist_eq_norm] using htδ
    have hlim : Tendsto (fun t => ‖(P k).eval t‖) (𝓝[(↑S : Set ℂ)ᶜ] t₀) (𝓝 ‖(P k).eval t₀‖) :=
      ((P k).continuous.norm.tendsto t₀).mono_left nhdsWithin_le_nhds
    refine (le_of_tendsto hlim hev).trans ?_
    calc 2 ^ d * ε ≤ 2 ^ d * (η / 2 ^ d) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = η := by field_simp
  -- the characteristic identity in `Cint`
  let Pc : ℕ → Cint S p := fun k => ⟨polyB S p (P k), polyB_mem_Cint _⟩
  have hid : c ^ d + ∑ i : Fin d, Pc i * c ^ (i : ℕ) = 0 := by
    apply Subtype.ext; apply Subtype.ext
    funext e
    have := charP_poly_identity hpfin hd (((c : Cint S p) : modAlg S p) : E → ℂ) P hP e
    simpa [Pc, polyB_apply] using this
  have hχP : ∀ k, χ (Pc k) = (P k).eval t₀ := by
    intro k
    simp only [Pc]
    rw [mk_polyB_eq, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]
  have h1 := congrArg χ hid
  rw [map_add, map_pow, hχc, one_pow, map_sum, map_zero] at h1
  have h2 : ∑ i : Fin d, χ (Pc i * c ^ (i : ℕ)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [map_mul, map_pow, hχc, one_pow, mul_one, hχP, hP0 i i.2]
  rw [h2, add_zero] at h1
  exact one_ne_zero h1

omit [T2Space X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] in
include hq hprop in
/-- `chart0 ∘ q : Ω → ℂ` is proper. -/
theorem isProperMap_TΩ : IsProperMap (fun x : Ωq q => chart0 (q x)) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuousOn_iff_continuous_domRestrict.1 (continuousOn_chart0_q hq), fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  have : ((↑) : Ωq q → X) '' ((fun x : Ωq q => chart0 (q x)) ⁻¹' K) =
      q ⁻¹' (((↑) : ℂ → RS) '' K) := by
    ext y
    constructor
    · rintro ⟨⟨y, z, hz⟩, hy, rfl⟩
      simp only [mem_preimage] at hy
      rw [← hz, chart0_coe] at hy
      exact ⟨z, hy, hz⟩
    · rintro ⟨z, hz, hzy⟩
      refine ⟨⟨y, z, hzy⟩, ?_, rfl⟩
      simp only [mem_preimage]
      rw [← hzy, chart0_coe]; exact hz
  rw [this]
  exact hprop.isCompact_preimage (hK.image continuous_coe)

set_option synthInstance.maxHeartbeats 200000 in
/-- **The compact model over `ℂ` is the point space of the integral closure.** -/
def ΨHomeo : Ωq q ≃ₜ AffPt (Cint S p) :=
  (Equiv.ofBijective _ ⟨injective_ΨC hq hι hqι hch hfib hrange hdense hprop hp hpfin,
    surjective_ΨC hq hι hqι hch hfib hrange hdense hprop hp hpfin⟩).toHomeomorphOfContinuousClosed
    (continuous_ΨC hq hι hqι hch hfib hrange hdense) (by
      have hc : Continuous fun χ : AffPt (Cint S p) => χ (coordC S p) := AffPt.continuous_apply _
      have hcomp : (fun χ : AffPt (Cint S p) => χ (coordC S p)) ∘ ΨC hq hι hqι hch hfib hrange hdense =
          fun x : Ωq q => chart0 (q x) := funext fun x => ΨC_coordC hq hι hqι hch hfib hrange hdense x
      have hP : IsProperMap ((fun χ : AffPt (Cint S p) => χ (coordC S p)) ∘
          ΨC hq hι hqι hch hfib hrange hdense) := by rw [hcomp]; exact isProperMap_TΩ hq hprop
      exact (isProperMap_of_comp_of_t2 (continuous_ΨC hq hι hqι hch hfib hrange hdense) hc hP).isClosedMap)

lemma ΨHomeo_apply (x : Ωq q) :
    ΨHomeo hq hι hqι hch hfib hrange hdense hprop hp hpfin x = ΨC hq hι hqι hch hfib hrange hdense x :=
  rfl

omit hq hι hqι hch hfib hrange hdense hprop hp hpfin

set_option synthInstance.maxHeartbeats 200000 in
/-- **Every finite covering of `ℂ ∖ S` has a compact model whose part over `ℂ` is the point space of
the integral closure of `ℂ[t]` in its moderate holomorphic functions.** -/
theorem exists_compactModel_pts (S : Finset ℂ) {E : Type} [TopologicalSpace E]
    {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)} (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X), T2Space X ∧ CompactSpace X ∧
      IsManifold 𝓘(ℂ) ω X ∧ ∃ (q : X → RS) (ι : E → X), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q ∧
        IsProperMap q ∧ (∀ y, (q ⁻¹' {y}).Finite) ∧ IsOpenEmbedding ι ∧ Dense (range ι) ∧
        range ι = q ⁻¹' (BS S)ᶜ ∧ (∀ e, q (ι e) = (((p e : ℂ)) : RS)) ∧
        ∃ Φ : Ωq q ≃ₜ AffPt (Cint S p), (∀ x, Φ x (coordC S p) = chart0 (q x)) ∧
          ∀ (x : Ωq q) (e : E), x.1 = ι e → ∀ c : Cint S p, Φ x c = ((c : modAlg S p) : E → ℂ) e := by
  obtain ⟨X, tX, cX, hT2, hcpt, hman, q, ι, hq, hprop, hfib, hι, hdense, hrange, hqι, hch⟩ :=
    exists_compact_model S hp hfin
  refine ⟨X, tX, cX, hT2, hcpt, hman, q, ι, hq, hprop, hfib, hι, hdense, hrange, hqι,
    ΨHomeo hq hι hqι hch hfib hrange hdense hprop hp hfin, fun x => ΨC_coordC hq hι hqι hch hfib hrange hdense x,
    fun x e hxe c => ?_⟩
  obtain ⟨x, hx⟩ := x
  subst hxe
  exact ΨC_ι hq hι hqι hch hfib hrange hdense e c

end Artin

end StableAdams.EtaleHomotopyType
