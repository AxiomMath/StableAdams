module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Generic linear coordinates for a hypersurface

For a nonzero `D ∈ ℂ[x₁, …, xₘ]` there is a linear automorphism `Φ` of `ℂᵐ` such that every axis
line meets `{y | D (Φ y) = 0}` in a finite set (`exists_linear_coords`).

* `lineEval D w v = D (w + T v) ∈ ℂ[T]`. Its coefficient in degree `N ≥ deg D` is the value at `v`
  of the degree-`N` homogeneous component (`lineEval_coeff`).
* The top homogeneous component `H` of `D` is nonzero. The columns of `Φ` are `eⱼ + s u`, where
  `H u ≠ 0` and `s` avoids finitely many values. For such `s`, `H` is nonzero on every column, and
  `det Φ = 1 + s ∑ uᵢ` is nonzero (the matrix determinant lemma).
-/

noncomputable section

open Polynomial Finset

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {m : ℕ}

/-- `D (w + T v)` as a polynomial in `T`. -/
def lineEval (D : MvPolynomial (Fin m) ℂ) (w v : Fin m → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i => C (w i) + C (v i) * X) D

lemma lineEval_eval (D : MvPolynomial (Fin m) ℂ) (w v : Fin m → ℂ) (t : ℂ) :
    (lineEval D w v).eval t = MvPolynomial.eval (fun i => w i + t * v i) D := by
  unfold lineEval
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    ring

/-- Top coefficients of products. -/
lemma prod_top {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ[X]) (d : ι → ℕ)
    (hd : ∀ i ∈ s, natDegree (f i) ≤ d i) :
    natDegree (∏ i ∈ s, f i) ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hd i (mem_insert_of_mem hi)
    have hda := hd a (mem_insert_self _ _)
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    exact ⟨natDegree_mul_le_of_le hda h1, by rw [coeff_mul_add_eq_of_natDegree_le hda h1, h2]⟩

lemma natDegree_lin_le (a b : ℂ) : natDegree (C a + C b * X) ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le b X).trans natDegree_X_le

lemma coeff_lin_one (a b : ℂ) : (C a + C b * X).coeff 1 = b := by simp

/-- Monomials along a line. -/
lemma lineEval_monomial (α : Fin m →₀ ℕ) (a : ℂ) (w v : Fin m → ℂ) :
    lineEval (MvPolynomial.monomial α a) w v = C a * ∏ i, (C (w i) + C (v i) * X) ^ α i := by
  unfold lineEval
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

lemma degree_eq_sum (α : Fin m →₀ ℕ) : α.degree = ∑ i, α i := by
  change ∑ i ∈ α.support, α i = ∑ i, α i
  exact Finset.sum_subset (subset_univ _) (fun i _ hi => by simpa using hi)

/-- Top coefficients of monomials along a line. -/
lemma lineEval_monomial_top (α : Fin m →₀ ℕ) (a : ℂ) (w v : Fin m → ℂ) {N : ℕ} (hN : α.degree ≤ N) :
    natDegree (lineEval (MvPolynomial.monomial α a) w v) ≤ N ∧
      (lineEval (MvPolynomial.monomial α a) w v).coeff N =
        if α.degree = N then a * ∏ i, v i ^ α i else 0 := by
  classical
  have hf : ∀ i ∈ (univ : Finset (Fin m)), natDegree ((C (w i) + C (v i) * X) ^ α i) ≤ α i := by
    intro i _
    have := natDegree_pow_le_of_le (α i) (natDegree_lin_le (w i) (v i))
    simpa using this
  obtain ⟨h1, h2⟩ := prod_top univ (fun i => (C (w i) + C (v i) * X) ^ α i) (fun i => α i) hf
  rw [← degree_eq_sum] at h1 h2
  rw [lineEval_monomial]
  have hcoef : ∀ i, ((C (w i) + C (v i) * X) ^ α i).coeff (α i) = v i ^ α i := by
    intro i
    have := coeff_pow_of_natDegree_le (m := α i) (natDegree_lin_le (w i) (v i))
    rw [mul_one] at this
    rw [this, coeff_lin_one]
  refine ⟨(natDegree_C_mul_le _ _).trans (h1.trans hN), ?_⟩
  rw [coeff_C_mul]
  split_ifs with h
  · rw [← h, h2]
    simp_rw [hcoef]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (lt_of_le_of_ne hN h)), mul_zero]

/-- **Top coefficients along a line.** -/
theorem lineEval_coeff (D : MvPolynomial (Fin m) ℂ) {N : ℕ} (hN : D.totalDegree ≤ N)
    (w v : Fin m → ℂ) :
    natDegree (lineEval D w v) ≤ N ∧
      (lineEval D w v).coeff N = MvPolynomial.eval v (MvPolynomial.homogeneousComponent N D) := by
  classical
  have hdeg : ∀ α ∈ D.support, α.degree ≤ N := fun α hα =>
    le_trans (MvPolynomial.le_totalDegree hα) hN
  have hsum : lineEval D w v =
      ∑ α ∈ D.support, lineEval (MvPolynomial.monomial α (D.coeff α)) w v := by
    conv_lhs => rw [D.as_sum]
    unfold lineEval
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact natDegree_sum_le_of_forall_le _ _ fun α hα =>
      (lineEval_monomial_top α _ w v (hdeg α hα)).1
  · rw [hsum, finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [(lineEval_monomial_top α _ w v (hdeg α hα)).2]
    split_ifs
    · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    · rfl

/-- **The top homogeneous component is nonzero.** -/
theorem homogeneousComponent_totalDegree_ne_zero {D : MvPolynomial (Fin m) ℂ} (hD : D ≠ 0) :
    MvPolynomial.homogeneousComponent D.totalDegree D ≠ 0 := by
  classical
  have hne : D.support.Nonempty := MvPolynomial.support_nonempty.2 hD
  obtain ⟨α, hα, hmax⟩ := D.support.exists_max_image (fun s => s.sum fun _ e => e) hne
  have hdeg : α.degree = D.totalDegree := by
    refine le_antisymm (MvPolynomial.le_totalDegree hα) ?_
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun s hs => hmax s hs
  intro h
  have : (MvPolynomial.homogeneousComponent D.totalDegree D).coeff α =
      (0 : MvPolynomial (Fin m) ℂ).coeff α := congrArg (fun p => p.coeff α) h
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg] at this
  exact (MvPolynomial.mem_support_iff.1 hα) this

/-- Nonzero polynomials take nonzero values. -/
theorem exists_eval_ne_zero' {H : MvPolynomial (Fin m) ℂ} (hH : H ≠ 0) :
    ∃ u : Fin m → ℂ, MvPolynomial.eval u H ≠ 0 := by
  by_contra h
  push Not at h
  exact hH (MvPolynomial.funext fun x => by simp [h x])

/-- Linear polynomials along a line have finitely many roots unless their top coefficient
vanishes. -/
lemma finite_roots_of_coeff_ne_zero {Q : ℂ[X]} {N : ℕ} (hQ : Q.coeff N ≠ 0) :
    {t : ℂ | Q.eval t = 0}.Finite := by
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  refine (Q.roots.toFinset.finite_toSet).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht
  simpa [Multiset.mem_toFinset, mem_roots hQ0] using ht

/-- **Generic linear coordinates.** -/
theorem exists_linear_coords {D : MvPolynomial (Fin m) ℂ} (hD : D ≠ 0) :
    ∃ Φ : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ), ∀ (w : Fin m → ℂ) (j : Fin m),
      {t : ℂ | MvPolynomial.eval (Φ (Function.update w j t)) D = 0}.Finite := by
  classical
  set N := D.totalDegree
  set H := MvPolynomial.homogeneousComponent N D
  have hH : H ≠ 0 := homogeneousComponent_totalDegree_ne_zero hD
  obtain ⟨u, hu⟩ := exists_eval_ne_zero' hH
  have hHhom : H.IsHomogeneous N := MvPolynomial.homogeneousComponent_isHomogeneous N D
  -- the direction polynomials `s ↦ H (eⱼ + s u)`
  have hQ : ∀ j : Fin m, (lineEval H (Pi.single j 1) u).coeff N ≠ 0 := by
    intro j
    rw [(lineEval_coeff H hHhom.totalDegree_le _ u).2,
      MvPolynomial.homogeneousComponent_eq_self hHhom]
    exact hu
  have hbad : ((⋃ j : Fin m, {s : ℂ | (lineEval H (Pi.single j 1) u).eval s = 0}) ∪
      {s : ℂ | 1 + s * ∑ i, u i = 0}).Finite := by
    refine (Set.finite_iUnion fun j => finite_roots_of_coeff_ne_zero (hQ j)).union ?_
    by_cases hsu : ∑ i, u i = 0
    · simp [hsu]
    · refine (Set.finite_singleton (-(∑ i, u i)⁻¹)).subset fun s hs => ?_
      simp only [Set.mem_ofPred_eq] at hs
      simp only [Set.mem_singleton_iff]
      field_simp
      linear_combination hs
  obtain ⟨s, hs⟩ := hbad.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists] at hs
  obtain ⟨hs1, hs2⟩ := hs
  -- the matrix with columns `eⱼ + s u`
  set M : Matrix (Fin m) (Fin m) ℂ :=
    1 + Matrix.replicateCol (Fin 1) (s • u) * Matrix.replicateRow (Fin 1) (fun _ => (1 : ℂ))
  have hdet : M.det ≠ 0 := by
    change (1 + Matrix.replicateCol (Fin 1) (s • u) *
      Matrix.replicateRow (Fin 1) (fun _ => (1 : ℂ))).det ≠ 0
    have h := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (s • u)
      (fun _ => (1 : ℂ))
    intro h0
    have h1 : 1 + (fun _ => (1 : ℂ)) ⬝ᵥ (s • u) = 0 := h.symm.trans h0
    apply hs2
    simpa [dotProduct, Finset.mul_sum, mul_comm] using h1
  have hdetL : LinearMap.det (Matrix.toLin' M) ≠ 0 := by rwa [LinearMap.det_toLin']
  set Φ := (Matrix.toLin' M).equivOfDetNeZero hdetL
  have hΦ : ∀ x, Φ x = M.mulVec x := fun x => by
    have := LinearMap.congr_fun (LinearEquiv.coe_ofIsUnitDet (f := Matrix.toLin' M)
      (v := Module.finBasis ℂ (Fin m → ℂ)) (v' := Module.finBasis ℂ (Fin m → ℂ))
      (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hdetL)) x
    rw [Matrix.toLin'_apply] at this
    exact this
  have hcol : ∀ j : Fin m, M.mulVec (Pi.single j 1) =
      fun i => (Pi.single j (1 : ℂ) : Fin m → ℂ) i + s * u i := by
    intro j
    ext i
    rw [Matrix.mulVec_single_one]
    simp only [Matrix.col, Matrix.transpose_apply, M, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_apply]
  refine ⟨Φ, fun w j => ?_⟩
  set v : Fin m → ℂ := fun i => (Pi.single j (1 : ℂ) : Fin m → ℂ) i + s * u i
  have hv : MvPolynomial.eval v H ≠ 0 := by
    have := hs1 j
    rwa [lineEval_eval] at this
  have hupd : ∀ t, Function.update w j t = w + (t - w j) • Pi.single j (1 : ℂ) := by
    intro t; ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi, Pi.single_apply, hi]
  have hline : ∀ t, MvPolynomial.eval (Φ (Function.update w j t)) D =
      (lineEval D (Φ w) v).eval (t - w j) := by
    intro t
    rw [lineEval_eval, hupd, map_add, map_smul, hΦ (Pi.single j 1), hcol]
    congr 1
  have hc : (lineEval D (Φ w) v).coeff N ≠ 0 := by
    rw [(lineEval_coeff D le_rfl _ v).2]; exact hv
  have hfin := (finite_roots_of_coeff_ne_zero hc).preimage (f := fun t : ℂ => t - w j)
    (fun t _ t' _ h => sub_left_injective h)
  refine hfin.subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at ht ⊢
  rwa [← hline]

end AnalyticLocal

end StableAdams.EtaleHomotopyType
