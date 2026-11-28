module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The Schwartz finiteness lemma

Let `E, F` be complex Hilbert spaces.

* `exists_finiteRange_near`: a compact operator `K : F →L F` is, up to operator norm `≤ 1/2`, an
  operator of finite rank (an `ε`-net of the image of a ball, and the orthogonal projection onto its
  span).
* `isFredholm_one_sub_compact`: hence `1 - K` is Fredholm (Neumann series plus a finite-rank
  perturbation); in particular its range has finite codimension.
* **`cofg_range_sub_compact`** (Schwartz; Forster 14.8 in this form): if `φ : E →L F` is surjective and
  `ψ : E →L F` is compact, then the range of `φ - ψ` has finite codimension. The orthogonal complement
  of `ker φ` gives a bounded right inverse `σ` of `φ`, and `(φ - ψ) σ = 1 - ψ σ`.
-/

noncomputable section

open Topology Filter Metric

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Compact operators are of finite rank up to norm `1/2`.** -/
lemma exists_finiteRange_near {K : F →L[ℂ] F} (hK : IsCompactOperator K) :
    ∃ K₀ : F →L[ℂ] F, LinearMap.HasFiniteRange K₀.toLinearMap ∧ ‖K - K₀‖ ≤ 1 / 2 := by
  obtain ⟨C, hC, hpre⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨t, -, htfin, hcov⟩ := finite_cover_balls_of_compact hC (e := r / 4) (by positivity)
  let S : Submodule ℂ F := Submodule.span ℂ t
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ htfin
  let P : F →L[ℂ] F := S.starProjection
  refine ⟨P ∘L K, ?_, ?_⟩
  · have hP : LinearMap.HasFiniteRange P.toLinearMap := by
      rw [LinearMap.hasFiniteRange_iff_range]
      have : LinearMap.range P.toLinearMap = S := Submodule.range_starProjection S
      rw [this]
      exact Submodule.fg_span htfin
    exact hP.comp_right K.toLinearMap
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    set s : ℝ := r / (2 * ‖x‖) with hs_def
    have hs : 0 < s := by positivity
    have hsx : (s : ℂ) • x ∈ ball (0 : F) r := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le, hs_def]
      field_simp
      linarith
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (hcov (hball hsx))
    have hmin : ‖K ((s : ℂ) • x) - P (K ((s : ℂ) • x))‖ ≤ ‖K ((s : ℂ) • x) - y‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
        (⟨y, Submodule.subset_span hyt⟩ : S)
    have hlt : ‖K ((s : ℂ) • x) - P (K ((s : ℂ) • x))‖ < r / 4 :=
      lt_of_le_of_lt hmin (by rw [← dist_eq_norm]; exact hy)
    have hlin : K ((s : ℂ) • x) - P (K ((s : ℂ) • x)) = (s : ℂ) • ((K - P ∘L K) x) := by
      simp [smul_sub]
    rw [hlin, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hlt
    have : ‖(K - P ∘L K) x‖ < (r / 4) / s := by
      rw [lt_div_iff₀ hs]; linarith
    rw [hs_def] at this
    have h2 : r / 4 / (r / (2 * ‖x‖)) = 1 / 2 * ‖x‖ := by field_simp; ring
    linarith

/-- **`1 - K` is Fredholm for compact `K`.** -/
lemma isFredholm_one_sub_compact {K : F →L[ℂ] F} (hK : IsCompactOperator K) :
    (1 - K).IsFredholm := by
  obtain ⟨K₀, hfin, hnorm⟩ := exists_finiteRange_near hK
  have hlt : ‖K - K₀‖ < 1 := by linarith
  have hinv : (1 - (K - K₀)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub _ hlt), by
      ext x
      show ((Units.oneSub (K - K₀) hlt : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) x = _
      rw [Units.val_oneSub]⟩
  have hneg : LinearMap.HasFiniteRange (-K₀).toLinearMap := by
    rw [LinearMap.hasFiniteRange_iff_range]
    have : LinearMap.range (-K₀).toLinearMap = LinearMap.range K₀.toLinearMap :=
      LinearMap.range_neg _
    rw [this]
    exact hfin
  have := hinv.isFredholm.add_hasFiniteRange hneg
  convert this using 1
  abel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A bounded right inverse of a surjective operator between Hilbert spaces. -/
lemma exists_rightInverse {φ : E →L[ℂ] F} (hφ : Function.Surjective φ) :
    ∃ σ : F →L[ℂ] E, φ ∘L σ = ContinuousLinearMap.id ℂ F := by
  let N : Submodule ℂ E := LinearMap.ker φ.toLinearMap
  have hNc : IsClosed (N : Set E) := φ.isClosed_ker
  have : CompleteSpace N := hNc.completeSpace_coe
  let φN : Nᗮ →L[ℂ] F := φ ∘L Nᗮ.subtypeL
  have hinj : Function.Injective φN := by
    intro a b hab
    have hk : ((a : E) - b) ∈ N := by
      show φ ((a : E) - b) = 0
      rw [map_sub]
      exact sub_eq_zero.2 hab
    have hk' : ((a : E) - b) ∈ Nᗮ := Nᗮ.sub_mem a.2 b.2
    have h0 : (a : E) - b = 0 := by
      have := Submodule.inf_orthogonal_eq_bot N
      rw [← Submodule.mem_bot ℂ, ← this]
      exact ⟨hk, hk'⟩
    exact Subtype.ext (sub_eq_zero.1 h0)
  have hsurj : Function.Surjective φN := by
    intro y
    obtain ⟨z, rfl⟩ := hφ y
    refine ⟨⟨Nᗮ.starProjection z, Nᗮ.starProjection_apply_mem z⟩, ?_⟩
    change φ (Nᗮ.starProjection z) = φ z
    have hdec : N.starProjection z + Nᗮ.starProjection z = z :=
      Submodule.starProjection_add_starProjection_orthogonal (K := N) z
    have hn : φ (N.starProjection z) = 0 := N.starProjection_apply_mem z
    conv_rhs => rw [← hdec]
    rw [map_add, hn, zero_add]
  let e : Nᗮ ≃L[ℂ] F := ContinuousLinearEquiv.ofBijective φN
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  refine ⟨Nᗮ.subtypeL ∘L e.symm.toContinuousLinearMap, ?_⟩
  ext y
  change φN (e.symm y) = y
  exact e.apply_symm_apply y

/-- **The Schwartz finiteness lemma**: surjective minus compact has range of finite codimension. -/
theorem cofg_range_sub_compact (φ ψ : E →L[ℂ] F) (hφ : Function.Surjective φ)
    (hψ : IsCompactOperator ψ) : (LinearMap.range (φ - ψ).toLinearMap).CoFG := by
  obtain ⟨σ, hσ⟩ := exists_rightInverse hφ
  have hK : IsCompactOperator (ψ ∘L σ) := hψ.comp_clm σ
  have hfred := isFredholm_one_sub_compact hK
  have heq : (φ - ψ) ∘L σ = 1 - ψ ∘L σ := by
    ext y
    have := congrArg (fun T : F →L[ℂ] F => T y) hσ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    simp [this]
  have hle : LinearMap.range (1 - ψ ∘L σ).toLinearMap ≤ LinearMap.range (φ - ψ).toLinearMap := by
    rintro _ ⟨y, rfl⟩
    refine ⟨σ y, ?_⟩
    have := congrArg (fun T : F →L[ℂ] F => T y) heq
    simpa using this
  exact hfred.finite_coker.of_le hle

end Artin

end StableAdams.EtaleHomotopyType
