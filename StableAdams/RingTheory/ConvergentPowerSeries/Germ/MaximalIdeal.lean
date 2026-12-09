module

public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.Taylor
public import Mathlib.RingTheory.Valuation.ValuationRing
public import StableAdams.RingTheory.ConvergentPowerSeries.Coordinate
public import StableAdams.RingTheory.MvPowerSeries.AdicComplete
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.RingTheory.ConvergentPowerSeries.EvalMul
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The maximal ideal of the analytic germ ring

For `A₀ = anGerm n`:
* `coordGerm i = polyGerm 0 (X i)` (the germ of `w ↦ w i`);
* `mem_coordIdeal_pow_iff`: `g ∈ (span coord)^k ↔ taylor g ∈ 𝔪^k` (no Taylor coefficients of total degree
  `< k`), for every `k` (including `0`);
* `maximalIdeal_eq_coordIdeal`: `IsLocalRing.maximalIdeal A₀ = span {coordGerm i}`, and it is `ker anGerm.val`;
* `mem_maximalIdeal_pow_iff_taylor`: the same for the powers of `IsLocalRing.maximalIdeal A₀`;
* `sub_truncBelow_mem`: a power series differs from its truncation `truncBelow k` below total
  degree `k` by an element of `𝔪^k`.
-/

noncomputable section

open Filter Topology MvPowerSeries

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open StableAdams.EtaleHomotopyType.AnalyticLocal Analytic

variable {n : ℕ}

local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ)

/-! ### Convergent decomposition along the least variable -/

lemma convNorm_leastVarShift_le (ρ : Radius n) (i : Fin n) (c : MvPowerSeries (Fin n) ℂ) :
    ConvNorm ρ (leastVarShift i c) ≤ ConvNorm ρ (divX i c) := by
  unfold ConvNorm
  refine ENNReal.tsum_le_tsum fun ν => ?_
  rw [coeff_leastVarShift, coeff_divX]
  split_ifs
  · exact le_rfl
  · simp

lemma leastVarShift_mem_conv (i : Fin n) {c : MvPowerSeries (Fin n) ℂ} (hc : c ∈ Conv ℂ n) :
    leastVarShift i c ∈ Conv ℂ n := by
  obtain ⟨ρ, hρ⟩ := divX_mem_conv i hc
  exact ⟨ρ, ne_top_of_le_ne_top hρ (convNorm_leastVarShift_le ρ i c)⟩

/-- The coordinate ideal of `Conv ℂ n`. -/
def convCoordIdeal (n : ℕ) : Ideal (Conv ℂ n) := Ideal.span (Set.range (convX ℂ (n := n)))

/-- A convergent series with no coefficients of total degree `< k` lies in `(span X)^k` of `Conv`. -/
theorem mem_convCoordIdeal_pow (k : ℕ) {c : Conv ℂ n}
    (hc : ∀ d : Fin n →₀ ℕ, Finsupp.degree d < k → coeff d (c : MvPowerSeries (Fin n) ℂ) = 0) :
    c ∈ convCoordIdeal n ^ k := by
  induction k generalizing c with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ k ih =>
    have h0 : constantCoeff (c : MvPowerSeries (Fin n) ℂ) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hc 0 (by simp)
    let D : Fin n → Conv ℂ n := fun i => ⟨leastVarShift i c, leastVarShift_mem_conv i c.2⟩
    have hsum : c = ∑ i, convX ℂ i * D i := by
      apply Subtype.ext
      rw [show ((∑ i, convX ℂ i * D i : Conv ℂ n) : MvPowerSeries (Fin n) ℂ) =
          ∑ i, ((convX ℂ i * D i : Conv ℂ n) : MvPowerSeries (Fin n) ℂ) from
        map_sum (Conv ℂ n).val _ _]
      simp only [Subalgebra.coe_mul, coe_convX, D]
      exact (sum_X_mul_leastVarShift h0).symm
    rw [hsum, pow_succ']
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih ?_)
    intro d hd
    change coeff d (leastVarShift i (c : MvPowerSeries (Fin n) ℂ)) = 0
    rw [coeff_leastVarShift]
    split_ifs
    · apply hc
      rw [map_add, Finsupp.degree_single]
      omega
    · rfl

/-! ### Coordinates of the germ ring -/

/-- The coordinate germ `w ↦ w i`. -/
def coordGerm (i : Fin n) : anGerm n := polyGerm 0 (MvPolynomial.X i)

/-- The coordinate ideal of `anGerm n`. -/
def coordIdeal (n : ℕ) : Ideal (anGerm n) := Ideal.span (Set.range (coordGerm (n := n)))

lemma evalHom_convX (i : Fin n) : evalHom n (convX ℂ i) = coordGerm i := by
  apply (taylor_injective (n := n))
  rw [taylor_evalHom, coe_convX, coordGerm, taylor_polyGerm_X]

lemma map_convCoordIdeal : (convCoordIdeal n).map (evalHom n) = coordIdeal n := by
  rw [convCoordIdeal, Ideal.map_span, coordIdeal]
  congr 1
  ext g
  simp [evalHom_convX]

/-- **`(span coord)^k` is the preimage of `𝔪^k` under the Taylor map.** -/
theorem mem_coordIdeal_pow_iff (k : ℕ) (g : anGerm n) :
    g ∈ coordIdeal n ^ k ↔ taylor n g ∈ 𝔪 ^ k := by
  constructor
  · intro hg
    have hle : coordIdeal n ≤ (𝔪).comap (taylor n : anGerm n →+* MvPowerSeries (Fin n) ℂ) := by
      rw [coordIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change taylor n (coordGerm i) ∈ 𝔪
      rw [coordGerm, taylor_polyGerm_X]
      exact X_mem_maximalIdeal i
    have h1 : coordIdeal n ^ k ≤ (𝔪 ^ k).comap (taylor n : anGerm n →+* MvPowerSeries (Fin n) ℂ) :=
      (Ideal.pow_right_mono hle k).trans (Ideal.le_comap_pow _ k)
    exact h1 hg
  · intro hg
    have hc := mem_convCoordIdeal_pow k (c := (evalEquiv n).symm g)
      ((mem_maximalIdeal_pow_iff k _).1 hg)
    have := Ideal.mem_map_of_mem (evalHom n) hc
    rw [Ideal.map_pow, map_convCoordIdeal] at this
    have he : evalHom n ((evalEquiv n).symm g) = g := (evalEquiv n).apply_symm_apply g
    rwa [he] at this

lemma val_eq_constantCoeff_taylor (g : anGerm n) :
    anGerm.val g = constantCoeff (taylor n g) := by
  rw [anGerm.val_eq_rep, ← evalSeries_zero_eq]
  exact (eventuallyEq_evalSeries_taylor g).eq_of_nhds

lemma mem_maximalIdeal_iff_val (g : anGerm n) :
    g ∈ IsLocalRing.maximalIdeal (anGerm n) ↔ anGerm.val g = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra h'
    exact h (anGerm.isUnit_of_val_ne_zero h')
  · intro h hu
    exact anGerm.val_ne_zero_of_isUnit hu h

/-- **The maximal ideal is generated by the coordinate germs.** -/
theorem maximalIdeal_eq_coordIdeal :
    IsLocalRing.maximalIdeal (anGerm n) = coordIdeal n := by
  ext g
  rw [mem_maximalIdeal_iff_val, val_eq_constantCoeff_taylor, ← mem_maximalIdeal_iff,
    ← pow_one (coordIdeal n), mem_coordIdeal_pow_iff 1, pow_one]

theorem mem_maximalIdeal_pow_iff_taylor (k : ℕ) (g : anGerm n) :
    g ∈ IsLocalRing.maximalIdeal (anGerm n) ^ k ↔ taylor n g ∈ 𝔪 ^ k := by
  rw [maximalIdeal_eq_coordIdeal, mem_coordIdeal_pow_iff]

/-! ### Truncation below a total degree -/

/-- The truncation of a series below total degree `k`, as a polynomial. -/
def truncBelow (k : ℕ) (F : MvPowerSeries (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ ν ∈ (Finset.range k).biUnion (degreeSet n), MvPolynomial.monomial ν (coeff ν F)

lemma sub_truncBelow_mem (k : ℕ) (F : MvPowerSeries (Fin n) ℂ) :
    F - (truncBelow k F : MvPowerSeries (Fin n) ℂ) ∈ 𝔪 ^ k := by
  classical
  rw [mem_maximalIdeal_pow_iff]
  intro d hd
  have hmem : d ∈ (Finset.range k).biUnion (degreeSet n) :=
    Finset.mem_biUnion.2 ⟨d.degree, Finset.mem_range.2 hd, mem_degreeSet.2 rfl⟩
  rw [map_sub, MvPolynomial.coeff_coe, truncBelow, MvPolynomial.coeff_sum,
    Finset.sum_eq_single_of_mem d hmem]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.2 (fun h => absurd h hb)]

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra
