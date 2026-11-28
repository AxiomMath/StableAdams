module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.DegreeHomotopyInvariance
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.FreeSummand
import Mathlib.Analysis.Complex.Tietze
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.DegreeTensorProduct
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneHomotopy
import StableAdams.AlgebraicTopology.KTheory.LineBundle.NowhereZeroSection
import StableAdams.AlgebraicTopology.KTheory.LineBundle.Invertible
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Line bundles on `ℂP¹` are classified by their degree: `Pic(ℂP¹) ≅ ℤ`

* rank-one projections of `ℂ²` (`proj_diag_real`, `proj_trace`, `proj_normSq`) and the inverse charts
  `c₀ (P₁₀ / P₀₀) = P`, `c₁ (P₀₁ / P₁₁) = P` (`c0_inv`, `c1_inv`); `line_ratio`: two fixed vectors of a rank-one
  projection are proportional;
* the circle `circ ⊆ Dk` as a quotient of `I` (`qN`, `isQuotientMap_qN`, `descend`);
* **`eq_one_of_isWind_zero`**: if the transition loop of two chart sections winds zero times, the sections glue
  (after rescaling one by `exp` of a Tietze extension of a logarithm along the circle) to a global nowhere-zero
  section, so the line is trivial; **`line_eq_one_of_degL_zero`**;
* **`degHom : Additive (VectS ℂP¹)ˣ →+ ℤ`**, injective (`degHom_injective`), with `deg Hᵏ = -k`
  (`degHom_zpow`); **`line_eq_hopf_zpow`**: every line is `H^(-deg)`.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory Topology
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open ProjectionFamilyClassifyingMap Hopf Wind

/-! ### Rank-one projections of `ℂ²` -/

theorem proj_herm (P : Grass 1 2) (i j : Fin 2) : P.1 j i = star (P.1 i j) := by
  have h := congrFun (congrFun (herm_of_proj P.2.1) j) i
  rw [conjTranspose_apply] at h
  rw [← h]

theorem proj_diag_real (P : Grass 1 2) (i : Fin 2) : P.1 i i = ((P.1 i i).re : ℂ) := by
  have h := proj_herm P i i
  exact Complex.ext rfl (by
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp; linarith)

theorem proj_trace (P : Grass 1 2) : P.1 0 0 + P.1 1 1 = 1 := by
  have h := (rank_eq_trace P.2.1.isIdempotentElem).symm
  rw [P.2.2, Matrix.trace_fin_two] at h
  simpa using h

theorem proj_trace_re (P : Grass 1 2) : (P.1 0 0).re + (P.1 1 1).re = 1 := by
  have := congrArg Complex.re (proj_trace P); simpa using this

theorem proj_normSq (P : Grass 1 2) : Complex.normSq (P.1 1 0) = (P.1 0 0).re * (P.1 1 1).re := by
  have hidem := congrFun (congrFun P.2.1.isIdempotentElem.eq 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, proj_herm P 1 0] at hidem
  have h := congrArg Complex.re hidem
  rw [Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.ofReal_re,
    proj_diag_real P 0, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h
  have ht := proj_trace_re P
  have : (P.1 1 1).re = 1 - (P.1 0 0).re := by linarith
  rw [this]; nlinarith

theorem proj_normSq' (P : Grass 1 2) : Complex.normSq (P.1 0 1) = (P.1 0 0).re * (P.1 1 1).re := by
  rw [proj_herm P 1 0, Complex.star_def, Complex.normSq_conj, proj_normSq]

theorem proj_col_fix (P : Grass 1 2) (j : Fin 2) : P.1 *ᵥ (fun i => P.1 i j) = fun i => P.1 i j := by
  funext i
  have := congrFun (congrFun P.2.1.isIdempotentElem.eq i) j
  rw [Matrix.mul_apply] at this
  simpa [mulVec, dotProduct] using this

/-- A nonzero vector can be normalised. -/
theorem exists_unit_smul {N : ℕ} {u : Fin N → ℂ} (hu : u ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ star (c • u) ⬝ᵥ (c • u) = 1 := by
  have hpos : 0 < star u ⬝ᵥ u := dotProduct_star_self_pos_iff.2 hu
  set r : ℝ := (star u ⬝ᵥ u).re
  have hr : star u ⬝ᵥ u = (r : ℂ) := dot_self_real u
  have hr0 : 0 < r := by
    have := (Complex.lt_def.1 hpos).1; simpa using this
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hcs : star c = c := Complex.conj_ofReal _
  refine ⟨c, Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 hr0).ne'), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hr, hcs, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne',
    Complex.ofReal_one]

theorem rho_smul_unit {u : Fin 2 → ℂ} (h : star u ⬝ᵥ u = 1) : rho u = 1 := h

/-- **A rank-one projection is `phiM` of any nonzero fixed vector.** -/
theorem phiM_eq_of_fix (P : Grass 1 2) {u : Fin 2 → ℂ} (hu : u ≠ 0) (hPu : P.1 *ᵥ u = u) : phiM u = P.1 := by
  obtain ⟨c, hc, hn⟩ := exists_unit_smul hu
  have hPc : P.1 *ᵥ (c • u) = c • u := by rw [mulVec_smul, hPu]
  rw [← phiM_smul hc, ← proj_eq_vecMulVec P hn hPc]
  unfold phiM
  rw [rho_smul_unit hn, inv_one, one_smul]

theorem c0_inv (P : Grass 1 2) (h0 : P.1 0 0 ≠ 0) (h : P.1 1 0 / P.1 0 0 ∈ Dk) : c0 ⟨_, h⟩ = P := by
  apply Subtype.ext
  change phiM ![1, P.1 1 0 / P.1 0 0] = P.1
  have hcol : (fun i => P.1 i 0) ≠ 0 := fun h' => h0 (congrFun h' 0)
  have e : (![1, P.1 1 0 / P.1 0 0] : Fin 2 → ℂ) = (P.1 0 0)⁻¹ • fun i => P.1 i 0 := by
    ext i; fin_cases i
    · simp [inv_mul_cancel₀ h0]
    · simp [div_eq_inv_mul]
  rw [e, phiM_smul (inv_ne_zero h0), phiM_eq_of_fix P hcol (proj_col_fix P 0)]

theorem c1_inv (P : Grass 1 2) (h1 : P.1 1 1 ≠ 0) (h : P.1 0 1 / P.1 1 1 ∈ Dk) : c1 ⟨_, h⟩ = P := by
  apply Subtype.ext
  change phiM ![P.1 0 1 / P.1 1 1, 1] = P.1
  have hcol : (fun i => P.1 i 1) ≠ 0 := fun h' => h1 (congrFun h' 1)
  have e : (![P.1 0 1 / P.1 1 1, 1] : Fin 2 → ℂ) = (P.1 1 1)⁻¹ • fun i => P.1 i 1 := by
    ext i; fin_cases i
    · simp [div_eq_inv_mul]
    · simp [inv_mul_cancel₀ h1]
  rw [e, phiM_smul (inv_ne_zero h1), phiM_eq_of_fix P hcol (proj_col_fix P 1)]

/-- The coordinate regions. -/
theorem region0 (P : Grass 1 2) (h : (P.1 1 1).re ≤ (P.1 0 0).re) :
    P.1 0 0 ≠ 0 ∧ P.1 1 0 / P.1 0 0 ∈ Dk := by
  have ht := proj_trace_re P
  have hn := proj_normSq P
  have hr0 : 0 < (P.1 0 0).re := by
    have : 0 ≤ Complex.normSq (P.1 1 0) := Complex.normSq_nonneg _
    nlinarith
  have h0 : P.1 0 0 ≠ 0 := fun e => by rw [e, Complex.zero_re] at hr0; exact lt_irrefl _ hr0
  refine ⟨h0, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_div]
  rw [div_le_one (norm_pos_iff.2 h0)]
  have hn0 : ‖P.1 0 0‖ = (P.1 0 0).re := by
    rw [proj_diag_real P 0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; simp
  rw [hn0]
  have hsq : ‖P.1 1 0‖ ^ 2 ≤ (P.1 0 0).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hn]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le two_ne_zero).1 hsq

theorem region1 (P : Grass 1 2) (h : (P.1 0 0).re ≤ (P.1 1 1).re) :
    P.1 1 1 ≠ 0 ∧ P.1 0 1 / P.1 1 1 ∈ Dk := by
  have ht := proj_trace_re P
  have hn := proj_normSq' P
  have hr1 : 0 < (P.1 1 1).re := by
    have : 0 ≤ Complex.normSq (P.1 0 1) := Complex.normSq_nonneg _
    nlinarith
  have h1 : P.1 1 1 ≠ 0 := fun e => by rw [e, Complex.zero_re] at hr1; exact lt_irrefl _ hr1
  refine ⟨h1, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_div]
  rw [div_le_one (norm_pos_iff.2 h1)]
  have hn1 : ‖P.1 1 1‖ = (P.1 1 1).re := by
    rw [proj_diag_real P 1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1]; simp
  rw [hn1]
  have hsq : ‖P.1 0 1‖ ^ 2 ≤ (P.1 1 1).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hn]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr1.le two_ne_zero).1 hsq

/-! ### Two fixed vectors of a rank-one projection -/

theorem line_ratio {N : ℕ} (P : Grass 1 N) {a b : Fin N → ℂ} (hPa : P.1 *ᵥ a = a) (hPb : P.1 *ᵥ b = b)
    (ha : a ≠ 0) : b = ((star a ⬝ᵥ b) / (star a ⬝ᵥ a)) • a := by
  set r : ℝ := (star a ⬝ᵥ a).re
  have hr : star a ⬝ᵥ a = (r : ℂ) := dot_self_real _
  have hr0 : 0 < r := by
    have := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 ha)).1; simpa using this
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hcs : star c = c := Complex.conj_ofReal _
  have hcc : c * c = (r : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr0.le, Complex.ofReal_inv]
  have hun : star (c • a) ⬝ᵥ (c • a) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hr, hcs, smul_eq_mul, smul_eq_mul, ← mul_assoc, hcc,
      inv_mul_cancel₀ (by exact_mod_cast hr0.ne')]
  have hPa' : P.1 *ᵥ (c • a) = c • a := by rw [mulVec_smul, hPa]
  have hPm : vecMulVec (c • a) (star (c • a)) = P.1 := proj_eq_vecMulVec P hun hPa'
  have := hPb
  rw [← hPm, vecMulVec_mulVec', star_smul, smul_dotProduct, hcs, smul_smul] at this
  calc b = (c • (star a ⬝ᵥ b) * c) • a := this.symm
    _ = _ := by rw [hr, smul_eq_mul, mul_comm c, mul_assoc, hcc, div_eq_mul_inv]

theorem continuous_dot {Y : Type} [TopologicalSpace Y] {N : ℕ} {u v : Y → Fin N → ℂ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun y => star (u y) ⬝ᵥ v y := by
  show Continuous fun y => ∑ i, star (u y i) * v y i
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hu).star.mul ((continuous_apply i).comp hv)

/-! ### The circle as a quotient of `I` -/

/-- The unit circle inside the disk. -/
def circ : Set Dk := {z | ‖(z : ℂ)‖ = 1}

theorem isClosed_circ : IsClosed circ := isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

theorem norm_wN (t : I) : ‖((wN t : Dk) : ℂ)‖ = 1 := by
  change ‖Complex.exp (-(tpi * (t : ℝ)))‖ = 1
  rw [Complex.norm_exp]; simp [tpi]

/-- `t ↦ e^{-2πit}` onto the circle. -/
def qN : C(I, circ) := ⟨fun t => ⟨wN t, norm_wN t⟩, Continuous.subtype_mk continuous_wN _⟩

theorem qN_surjective : Surjective qN := by
  rintro ⟨z, hz⟩
  change ‖(z : ℂ)‖ = 1 at hz
  have hz' : (z : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hz, Complex.ofReal_one, one_mul] at this; exact this.symm
  have hpi := Real.pi_pos
  have hle := Complex.arg_le_pi (z : ℂ)
  have hlt := Complex.neg_pi_lt_arg (z : ℂ)
  set θ := Complex.arg (z : ℂ)
  by_cases hθ : θ ≤ 0
  · refine ⟨⟨-θ / (2 * Real.pi), ⟨by apply div_nonneg <;> linarith, by
      rw [div_le_one (by linarith)]; linarith⟩⟩, Subtype.ext (Subtype.ext ?_)⟩
    change Complex.exp (-(tpi * ((-θ / (2 * Real.pi) : ℝ) : ℂ))) = z
    rw [hz']; congr 1
    push_cast; field_simp
  · push Not at hθ
    refine ⟨⟨1 - θ / (2 * Real.pi), ⟨by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith, by
      have : 0 ≤ θ / (2 * Real.pi) := div_nonneg hθ.le (by linarith)
      linarith⟩⟩, Subtype.ext (Subtype.ext ?_)⟩
    change Complex.exp (-(tpi * ((1 - θ / (2 * Real.pi) : ℝ) : ℂ))) = z
    rw [hz']
    have e : -(tpi * ((1 - θ / (2 * Real.pi) : ℝ) : ℂ)) = (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by
      push_cast; field_simp; ring
    rw [e, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem isQuotientMap_qN : IsQuotientMap qN :=
  IsQuotientMap.of_surjective_continuous qN_surjective qN.continuous

theorem wN_eq_wN {t t' : I} (h : wN t = wN t') : t = t' ∨ ((t : ℝ) = 0 ∧ (t' : ℝ) = 1) ∨
    ((t : ℝ) = 1 ∧ (t' : ℝ) = 0) := by
  have h' := congrArg Subtype.val h
  change Complex.exp (-(tpi * (t : ℝ))) = Complex.exp (-(tpi * (t' : ℝ))) at h'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  have hc : (((t' : ℝ) - t : ℝ) : ℂ) = n := by
    apply mul_right_cancel₀ twoPiI_ne
    push_cast
    linear_combination hn
  have hr : (t' : ℝ) - t = n := by exact_mod_cast hc
  have h1 := t.2.1; have h2 := t.2.2; have h3 := t'.2.1; have h4 := t'.2.2
  have hn1 : (n : ℝ) ≤ 1 := by linarith
  have hn2 : (-1 : ℝ) ≤ n := by linarith
  have hn1' : n ≤ 1 := by exact_mod_cast hn1
  have hn2' : -1 ≤ n := by exact_mod_cast hn2
  interval_cases n
  · right; right; push_cast at hr; constructor <;> linarith
  · left; push_cast at hr; exact Subtype.ext (by linarith)
  · right; left; push_cast at hr; constructor <;> linarith

theorem descend_fac (Λ : C(I, ℂ)) (h01 : Λ 0 = Λ 1) : FactorsThrough Λ qN := fun a b hab => by
    have := wN_eq_wN (congrArg Subtype.val hab)
    rcases this with e | ⟨e0, e1⟩ | ⟨e1, e0⟩
    · rw [e]
    · rw [show a = 0 from Subtype.ext e0, show b = 1 from Subtype.ext e1, h01]
    · rw [show a = 1 from Subtype.ext e1, show b = 0 from Subtype.ext e0, h01]

/-- Descending a loop to the circle. -/
def descend (Λ : C(I, ℂ)) (h01 : Λ 0 = Λ 1) : C(circ, ℂ) := isQuotientMap_qN.lift Λ (descend_fac Λ h01)

theorem descend_qN (Λ : C(I, ℂ)) (h01 : Λ 0 = Λ 1) (t : I) : descend Λ h01 (qN t) = Λ t :=
  DFunLike.congr_fun (isQuotientMap_qN.lift_comp Λ (descend_fac Λ h01)) t

/-! ### Gluing two chart sections along a loop of winding number zero -/

section Glue

variable {f : C(Grass 1 2, MS)} (hf1 : ∀ x, (f x).1 = 1) {N : ℕ} (s0 : Sec (f.comp c0) N) (s1 : Sec (f.comp c1) N)

theorem dot_s0_pos (t : I) : 0 < (star (s0.s (wP t)) ⬝ᵥ s0.s (wP t)).re := by
  have := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 (s0.ne (wP t)))).1; simpa using this

/-- A logarithm of `|s₀|² / ⟨s₀, s₁⟩` along the circle. -/
def logL : C(I, ℂ) :=
  ⟨fun t => (Real.log (star (s0.s (wP t)) ⬝ᵥ s0.s (wP t)).re : ℂ) - lift (trL hf1 s0 s1) t, by
    refine (Complex.continuous_ofReal.comp ?_).sub (lift (trL hf1 s0 s1)).continuous
    refine Continuous.log (Complex.continuous_re.comp (continuous_dot (s0.cont.comp continuous_wP)
      (s0.cont.comp continuous_wP))) fun t => (dot_s0_pos s0 t).ne'⟩

theorem logL_spec (t : I) : Complex.exp (logL hf1 s0 s1 t) •  s1.s (wN t) = s0.s (wP t) := by
  change Complex.exp ((Real.log (star (s0.s (wP t)) ⬝ᵥ s0.s (wP t)).re : ℂ) - lift (trL hf1 s0 s1) t) • _ = _
  rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (dot_s0_pos s0 t), lift_spec,
    ← dot_self_real]
  have hP := matF_grass s0.good (fun z => hf1 (c0 z)) (wP t)
  have e : matF (f.comp c1) N (wN t) = matF (f.comp c0) N (wP t) := by
    change matF f N (c1 (wN t)) = matF f N (c0 (wP t))
    rw [chart_circle]
  have h1 : matF (f.comp c0) N (wP t) *ᵥ s1.s (wN t) = s1.s (wN t) := by rw [← e]; exact s1.fix _
  have hr := line_ratio ⟨_, hP⟩ (s0.fix (wP t)) h1 (s0.ne _)
  have hγ : star (s0.s (wP t)) ⬝ᵥ s1.s (wN t) ≠ 0 := trans_ne hf1 s0 s1 t
  have hρ : star (s0.s (wP t)) ⬝ᵥ s0.s (wP t) ≠ 0 :=
    ne_of_gt (dotProduct_star_self_pos_iff.2 (s0.ne _))
  have hγv : ((trL hf1 s0 s1 t : Cx) : ℂ) = star (s0.s (wP t)) ⬝ᵥ s1.s (wN t) := rfl
  rw [hγv]
  conv_lhs => arg 2; rw [hr]
  rw [smul_smul]
  rw [div_mul_div_cancel₀ hγ, div_self hρ, one_smul]

theorem logL_loop (h : IsWind (trL hf1 s0 s1) 0) : logL hf1 s0 s1 0 = logL hf1 s0 s1 1 := by
  change (Real.log (star (s0.s (wP 0)) ⬝ᵥ s0.s (wP 0)).re : ℂ) - lift (trL hf1 s0 s1) 0 =
    (Real.log (star (s0.s (wP 1)) ⬝ᵥ s0.s (wP 1)).re : ℂ) - lift (trL hf1 s0 s1) 1
  rw [IsWind] at h
  rw [wP_zero_one]
  simp only [Int.cast_zero, zero_mul] at h
  linear_combination h

/-- **Chart sections with a transition loop of winding number zero glue: the line is trivial.** -/
theorem eq_one_of_isWind_zero (h : IsWind (trL hf1 s0 s1) 0) : (⟦f⟧ : VectS (Grass 1 2)) = 1 := by
  classical
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_circ
    (descend (logL hf1 s0 s1) (logL_loop hf1 s0 s1 h))
  have hGq : ∀ t, G (wN t) = logL hf1 s0 s1 t := fun t => by
    have := DFunLike.congr_fun hG (qN t)
    rw [ContinuousMap.restrict_apply, descend_qN] at this
    exact this
  have hglue : ∀ z : Dk, ‖(z : ℂ)‖ = 1 → ∀ hz' : starRingEnd ℂ (z : ℂ) ∈ Dk,
      Complex.exp (G z) • s1.s z = s0.s ⟨_, hz'⟩ := by
    intro z hz hz'
    obtain ⟨t, ht⟩ := qN_surjective ⟨z, hz⟩
    have hzt : wN t = z := congrArg Subtype.val ht
    subst hzt
    have hwt : wP t = ⟨_, hz'⟩ := Subtype.ext (by
      change Complex.exp (tpi * (t : ℝ)) = starRingEnd ℂ (Complex.exp (-(tpi * (t : ℝ))))
      rw [← Complex.exp_conj]; congr 1
      simp only [tpi, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring)
    rw [hGq, logL_spec, hwt]
  let a : Grass 1 2 → ℝ := fun P => (P.1 1 1).re
  let b : Grass 1 2 → ℝ := fun P => (P.1 0 0).re
  let f0 : Grass 1 2 → Fin N → ℂ := fun P =>
    if hP : P.1 1 0 / P.1 0 0 ∈ Dk then s0.s ⟨_, hP⟩ else 0
  let f1 : Grass 1 2 → Fin N → ℂ := fun P =>
    if hP : P.1 0 1 / P.1 1 1 ∈ Dk then Complex.exp (G ⟨_, hP⟩) • s1.s ⟨_, hP⟩ else 0
  let s : Grass 1 2 → Fin N → ℂ := fun P => if a P ≤ b P then f0 P else f1 P
  have hent : ∀ (Y : Set (Grass 1 2)) (i j : Fin 2), Continuous fun P : Y => ((P : Grass 1 2) : Matrix _ _ ℂ) i j :=
    fun Y i j => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j
  have ha : Continuous a := Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 1 1)
  have hb : Continuous b := Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
  have hc0 : ContinuousOn f0 {P | a P ≤ b P} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (s0.cont.comp (Continuous.subtype_mk ((hent {P | a P ≤ b P} 1 0).div (hent _ 0 0)
      fun P => (region0 P.1 P.2).1) fun P => (region0 P.1 P.2).2)).congr fun P => ?_
    show _ = f0 P.1
    simp only [f0]; rw [dite_eq_left (region0 P.1 P.2).2]; rfl
  have hc1 : ContinuousOn f1 {P | b P ≤ a P} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hz := Continuous.subtype_mk ((hent {P | b P ≤ a P} 0 1).div (hent _ 1 1) fun P => (region1 P.1 P.2).1)
      (fun P => (region1 P.1 P.2).2)
    refine ((Complex.continuous_exp.comp (G.continuous.comp hz)).smul (s1.cont.comp hz)).congr fun P => ?_
    show _ = f1 P.1
    simp only [f1]; rw [dite_eq_left (region1 P.1 P.2).2]; rfl
  have hfg : ∀ P, a P = b P → f0 P = f1 P := by
    intro P hab
    obtain ⟨h0, hw⟩ := region0 P hab.le
    obtain ⟨h1, hz⟩ := region1 P hab.ge
    simp only [f0, f1, dite_eq_left hw, dite_eq_left hz]
    have hr : P.1 0 0 = P.1 1 1 := by
      rw [proj_diag_real P 0, proj_diag_real P 1]; exact congrArg _ hab.symm
    have hc11 : starRingEnd ℂ (P.1 1 1) = P.1 1 1 := by rw [proj_diag_real P 1, Complex.conj_ofReal]
    have hconj : starRingEnd ℂ (P.1 0 1 / P.1 1 1) = P.1 1 0 / P.1 0 0 := by
      rw [map_div₀, hc11, ← Complex.star_def, ← proj_herm P 0 1, hr]
    have hn : ‖P.1 0 1 / P.1 1 1‖ = 1 := by
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, proj_normSq']
      have e1 : Complex.normSq (P.1 1 1) = (P.1 1 1).re * (P.1 1 1).re := by
        conv_lhs => rw [proj_diag_real P 1]
        exact Complex.normSq_ofReal _
      rw [e1]
      change b P * a P = a P * a P
      rw [hab]
    have hz' : starRingEnd ℂ (P.1 0 1 / P.1 1 1) ∈ Dk := hconj ▸ hw
    rw [hglue ⟨_, hz⟩ hn hz']
    congr 1
    exact Subtype.ext hconj.symm
  have hs : Continuous s := continuous_if_le ha hb hc0 hc1 hfg
  have cov0 : ∀ P, a P ≤ b P → ∃ y, c0 y = P ∧ s P = s0.s y := fun P hP =>
    ⟨_, c0_inv P (region0 P hP).1 (region0 P hP).2, by
      simp only [s, ite_eq_left hP, f0, dite_eq_left (region0 P hP).2]⟩
  have cov1 : ∀ P, ¬ a P ≤ b P → ∃ y, c1 y = P ∧ s P = Complex.exp (G y) • s1.s y := fun P hP =>
    ⟨_, c1_inv P (region1 P (le_of_not_ge hP)).1 (region1 P (le_of_not_ge hP)).2, by
      simp only [s, ite_eq_right hP, f1, dite_eq_left (region1 P (le_of_not_ge hP)).2]⟩
  have hGood : Good f N := by
    intro P n hn
    by_cases hP : a P ≤ b P
    · obtain ⟨y, rfl, -⟩ := cov0 P hP
      exact s0.good y n hn
    · obtain ⟨y, rfl, -⟩ := cov1 P hP
      exact s1.good y n hn
  refine eq_one_of_section hf1 hGood s hs (fun P => ?_) (fun P => ?_)
  · by_cases hP : a P ≤ b P
    · obtain ⟨y, rfl, hsy⟩ := cov0 P hP
      rw [hsy]; exact s0.fix y
    · obtain ⟨y, rfl, hsy⟩ := cov1 P hP
      rw [hsy, mulVec_smul]; exact congrArg _ (s1.fix y)
  · by_cases hP : a P ≤ b P
    · obtain ⟨y, -, hsy⟩ := cov0 P hP
      rw [hsy]; exact s0.ne y
    · obtain ⟨y, -, hsy⟩ := cov1 P hP
      rw [hsy]; exact smul_ne_zero (Complex.exp_ne_zero _) (s1.ne y)

end Glue

/-- **A line on `ℂP¹` of degree zero is trivial.** -/
theorem line_eq_one_of_degL_zero {L : VectS (Grass 1 2)} (hL : IsLine L) (h : degL L hL = 0) : L = 1 := by
  induction L using Quotient.inductionOn with | h f => ?_
  have hd := hasDeg_of_mk f hL
  rw [h] at hd
  obtain ⟨N, s0, s1, hw⟩ := hd
  exact eq_one_of_isWind_zero hL s0 s1 hw

/-! ### `Pic(ℂP¹) ≅ ℤ` -/

theorem isLine_unit {X : Type} [TopologicalSpace X] [CompactSpace X] (u : (VectS X)ˣ) : IsLine (u : VectS X) :=
  fun x => by
    have h := congrArg (fun v => rankS v x) u.mul_inv
    simp only [rankS_mul] at h
    exact Nat.eq_one_of_mul_eq_one_right h

/-- **The degree on `Pic(ℂP¹)`.** -/
def degHom : Additive (VectS (Grass 1 2))ˣ →+ ℤ :=
  AddMonoidHom.mk' (fun u => degL ((Additive.toMul u : (VectS (Grass 1 2))ˣ) : VectS (Grass 1 2)) (isLine_unit _))
    fun u v => by
      change degL (((Additive.toMul u * Additive.toMul v : (VectS (Grass 1 2))ˣ)) : VectS (Grass 1 2)) _ = _
      rw [degL_congr _ (isLine_mul (isLine_unit _) (isLine_unit _)) (Units.val_mul _ _), degL_mul]

theorem degHom_apply (u : (VectS (Grass 1 2))ˣ) : degHom (Additive.ofMul u) = degL (u : VectS (Grass 1 2)) (isLine_unit u) := rfl

theorem degHom_hopf : degHom (Additive.ofMul hopfUnit) = -1 := by
  rw [degHom_apply, degL_congr _ isLine_hopf hopfUnit_val, degL_hopf]

theorem degHom_zpow (k : ℤ) : degHom (Additive.ofMul (hopfUnit ^ k)) = -k := by
  rw [ofMul_zpow, map_zsmul, degHom_hopf, smul_eq_mul, mul_neg_one]

theorem degHom_injective : Injective degHom := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 := line_eq_one_of_degL_zero (isLine_unit (Additive.toMul u)) hu
  have : Additive.toMul u = 1 := Units.ext h1
  rw [← ofMul_toMul u, this, ofMul_one]

/-- **Every unit of `VectS (ℂP¹)` is a power of the Hopf line.** -/
theorem unit_eq_hopf_zpow (u : (VectS (Grass 1 2))ˣ) : u = hopfUnit ^ (-degHom (Additive.ofMul u)) := by
  have := degHom_injective (a₁ := Additive.ofMul u) (a₂ := Additive.ofMul (hopfUnit ^ (-degHom (Additive.ofMul u))))
    (by rw [degHom_zpow, neg_neg])
  exact this

/-- **Every line on `ℂP¹` is `H ^ (-deg L)`.** -/
theorem line_eq_hopf_zpow {L : VectS (Grass 1 2)} (hL : IsLine L) :
    L = ((hopfUnit ^ (-degL L hL) : (VectS (Grass 1 2))ˣ) : VectS (Grass 1 2)) := by
  obtain ⟨L', -, hLL⟩ := exists_inv_line hL
  let u : (VectS (Grass 1 2))ˣ := Units.mkOfMulEqOne L L' hLL
  have hu : (u : VectS (Grass 1 2)) = L := rfl
  have hd : degHom (Additive.ofMul u) = degL L hL := degL_congr (isLine_unit u) hL hu
  have := congrArg Units.val (unit_eq_hopf_zpow u)
  rw [hu, hd] at this
  exact this

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
