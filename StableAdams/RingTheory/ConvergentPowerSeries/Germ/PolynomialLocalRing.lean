module

public import StableAdams.RingTheory.Flat.FaithfullyFlat.CompletionEquiv
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Valuation.ValuationRing
public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.Taylor
public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.Translation
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.CategoryTheory.Category.Init
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Positivity.Finset
import StableAdams.RingTheory.ConvergentPowerSeries.Germ.MaximalIdeal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The polynomial local ring at `y` and the analytic germs at `y`

For `P = MvPolynomial (Fin n) ℂ`, `ev_y = aeval y`,
`m_y = ker ev_y` (maximal) and `R_y = Localization.AtPrime m_y`:
* `shiftEquiv y : P ≃ₐ[ℂ] P`, `X i ↦ X i + C (y i)`, and `taylor_polyGerm y p = shift y p`;
* `locGerm y : R_y →ₐ[ℂ] anGerm n` and `locAt y : R_y →ₐ[ℂ] anGermAt y`, extending `polyGerm y` and
  `polyAt y` (denominators have nonzero value at `y`, hence are units), with `transEquiv y ∘ locAt y = locGerm y`;
* both are local, with residue evaluation `ev_y`, and induce bijections of every Taylor quotient;
* **`faithfullyFlat_locAt`**: `Module.FaithfullyFlat R_y (anGermAt y)` for the algebra structure
  `(locAt y).toRingHom.toAlgebra`, through the explicit completion comparison.
-/

noncomputable section

open Filter Topology MvPowerSeries IsLocalRing

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open StableAdams.EtaleHomotopyType.AnalyticLocal Analytic

variable {n : ℕ}

local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ)

/-! ### The shift -/

/-- The shift `X i ↦ X i + C (y i)`. -/
def shiftEquiv (y : Fin n → ℂ) : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (y i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (y i))
    (MvPolynomial.algHom_ext fun i => by simp)
    (MvPolynomial.algHom_ext fun i => by simp)

lemma shiftEquiv_X (y : Fin n → ℂ) (i : Fin n) :
    shiftEquiv y (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (y i) := by
  simp [shiftEquiv]

lemma shiftEquiv_symm_X (y : Fin n → ℂ) (i : Fin n) :
    (shiftEquiv y).symm (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (y i) := by
  simp [shiftEquiv]

/-- **The Taylor series of a polynomial germ at `y` is the shifted polynomial.** -/
theorem taylor_polyGerm (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    taylor n (polyGerm y p) = ((shiftEquiv y p : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) := by
  have h : (taylor n).comp (polyGerm y) =
      (MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp (shiftEquiv y).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    have hX : polyGerm y (MvPolynomial.X i) = algebraMap ℂ (anGerm n) (y i) + coordGerm i := by
      apply Subtype.ext
      refine Germ.coe_eq.2 (Eventually.of_forall fun w => ?_)
      simp
    simp only [AlgHom.comp_apply, hX, map_add, taylor_algebraMap, coordGerm, taylor_polyGerm_X,
      MvPolynomial.coeToMvPowerSeries.algHom_apply]
    change _ = (MvPowerSeries.map (algebraMap ℂ ℂ))
      ((shiftEquiv y (MvPolynomial.X i) : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ)
    rw [shiftEquiv_X, MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_C, add_comm,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, map_add, MvPowerSeries.map_X,
      MvPowerSeries.map_C]
  have := congrArg (fun φ => φ p) h
  simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using this

/-! ### Polynomials in powers of the coordinate ideal -/

/-- The coordinate ideal of `P`. -/
def polyCoordIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span (Set.range (MvPolynomial.X (R := ℂ) (σ := Fin n)))

lemma monomial_mem_polyCoordIdeal_pow (ν : Fin n →₀ ℕ) (a : ℂ) :
    MvPolynomial.monomial ν a ∈ polyCoordIdeal n ^ ν.degree := by
  classical
  rw [MvPolynomial.monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  change _ ∈ polyCoordIdeal n ^ (∑ i ∈ ν.support, ν i)
  rw [Finsupp.prod, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod (I := fun i => polyCoordIdeal n ^ ν i) fun i _ =>
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

/-- A polynomial whose power-series image lies in `𝔪^k` lies in `(span X)^k`. -/
theorem mem_polyCoordIdeal_pow_of_coe (k : ℕ) {q : MvPolynomial (Fin n) ℂ}
    (hq : (q : MvPowerSeries (Fin n) ℂ) ∈ 𝔪 ^ k) : q ∈ polyCoordIdeal n ^ k := by
  classical
  rw [q.as_sum]
  refine Ideal.sum_mem _ fun ν hν => ?_
  by_cases hdeg : ν.degree < k
  · have h0 := (mem_maximalIdeal_pow_iff k _).1 hq ν hdeg
    rw [MvPolynomial.coeff_coe] at h0
    rw [h0, MvPolynomial.monomial_zero]
    exact Ideal.zero_mem _
  · exact Ideal.pow_le_pow_right (not_lt.1 hdeg) (monomial_mem_polyCoordIdeal_pow ν _)

/-! ### The evaluation ideal -/

/-- Evaluation at `y`. -/
abbrev evY (y : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval y

/-- The maximal ideal `m_y = ker ev_y`. -/
abbrev mY (y : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) := RingHom.ker (evY y).toRingHom

lemma evY_surjective (y : Fin n → ℂ) : Function.Surjective (evY y) :=
  fun a => ⟨MvPolynomial.C a, by simp⟩

instance mY_isMaximal (y : Fin n → ℂ) : (mY y).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evY_surjective y)

lemma shiftEquiv_symm_polyCoordIdeal_le (y : Fin n → ℂ) :
    (polyCoordIdeal n).map (shiftEquiv y).symm.toAlgHom.toRingHom ≤ mY y := by
  rw [polyCoordIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  change (shiftEquiv y).symm (MvPolynomial.X i) ∈ mY y
  rw [shiftEquiv_symm_X, RingHom.mem_ker]
  simp

/-- `p ∈ m_y^k` when the Taylor series of its germ at `y` lies in `𝔪^k`. -/
theorem mem_mY_pow_of_taylor (y : Fin n → ℂ) (k : ℕ) {p : MvPolynomial (Fin n) ℂ}
    (hp : taylor n (polyGerm y p) ∈ 𝔪 ^ k) : p ∈ mY y ^ k := by
  rw [taylor_polyGerm] at hp
  have h1 := mem_polyCoordIdeal_pow_of_coe k hp
  have h2 := Ideal.mem_map_of_mem (shiftEquiv y).symm.toAlgHom.toRingHom h1
  rw [Ideal.map_pow] at h2
  have h3 : (shiftEquiv y).symm.toAlgHom.toRingHom (shiftEquiv y p) = p :=
    (shiftEquiv y).symm_apply_apply p
  rw [h3] at h2
  exact Ideal.pow_right_mono (shiftEquiv_symm_polyCoordIdeal_le y) k h2

/-! ### The polynomial local ring and its map to analytic germs -/

/-- The polynomial local ring `R_y = P_{m_y}`. -/
abbrev Ry (y : Fin n → ℂ) := Localization.AtPrime (mY y)

lemma val_polyGerm (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    anGerm.val (polyGerm y p) = evY y p := by
  change MvPolynomial.eval (y + 0) p = _
  simp [MvPolynomial.aeval_eq_eval]

lemma isUnit_polyGerm (y : Fin n → ℂ) (s : (mY y).primeCompl) : IsUnit (polyGerm y (s : MvPolynomial (Fin n) ℂ)) := by
  apply anGerm.isUnit_of_val_ne_zero
  rw [val_polyGerm]
  intro h
  exact s.2 (RingHom.mem_ker.2 h)

lemma isUnit_polyAt (y : Fin n → ℂ) (s : (mY y).primeCompl) : IsUnit (polyAt y (s : MvPolynomial (Fin n) ℂ)) := by
  have := (isUnit_polyGerm y s).map (transEquiv y).symm
  rwa [transEquiv_symm_polyGerm] at this

/-- **`R_y →ₐ[ℂ] anGerm n`**, extending `polyGerm y`. -/
def locGerm (y : Fin n → ℂ) : Ry y →ₐ[ℂ] anGerm n :=
  IsLocalization.liftAlgHom (M := (mY y).primeCompl) (f := polyGerm y) (isUnit_polyGerm y)

/-- **`R_y →ₐ[ℂ] anGermAt y`**, extending `polyAt y`. -/
def locAt (y : Fin n → ℂ) : Ry y →ₐ[ℂ] anGermAt y :=
  IsLocalization.liftAlgHom (M := (mY y).primeCompl) (f := polyAt y) (isUnit_polyAt y)

lemma locGerm_algebraMap (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    locGerm y (algebraMap _ (Ry y) p) = polyGerm y p :=
  IsLocalization.lift_eq _ p

lemma locAt_algebraMap (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    locAt y (algebraMap _ (Ry y) p) = polyAt y p :=
  IsLocalization.lift_eq _ p

/-- **Compatibility with the translation**: `τ_y ∘ locAt y = locGerm y`. -/
theorem transEquiv_comp_locAt (y : Fin n → ℂ) :
    ((transEquiv y).toAlgHom.comp (locAt y) : Ry y →+* anGerm n) = locGerm y := by
  apply IsLocalization.ringHom_ext (mY y).primeCompl
  ext p
  · simp [locAt_algebraMap, locGerm_algebraMap, transEquiv_polyAt_apply]
  · simp [locAt_algebraMap, locGerm_algebraMap, transEquiv_polyAt_apply]

lemma transEquiv_locAt (y : Fin n → ℂ) (x : Ry y) : transEquiv y (locAt y x) = locGerm y x :=
  congrArg (fun φ : Ry y →+* anGerm n => φ x) (transEquiv_comp_locAt y)

/-- The residue map of `locGerm y` is evaluation at `y`. -/
theorem val_locGerm (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) (s : (mY y).primeCompl) :
    anGerm.val (locGerm y (IsLocalization.mk' (Ry y) p s)) = evY y p / evY y (s : MvPolynomial (Fin n) ℂ) := by
  have h := IsLocalization.mk'_spec (Ry y) p s
  have h2 := congrArg (fun x => anGerm.val (locGerm y x)) h
  simp only [map_mul, locGerm_algebraMap, val_polyGerm] at h2
  have hs : evY y (s : MvPolynomial (Fin n) ℂ) ≠ 0 := fun h0 => s.2 (RingHom.mem_ker.2 h0)
  rw [eq_div_iff hs]
  exact h2

instance isLocalHom_locGerm (y : Fin n → ℂ) : IsLocalHom (locGerm y : Ry y →+* anGerm n) := by
  constructor
  intro x hx
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (mY y).primeCompl x
  have hv := anGerm.val_ne_zero_of_isUnit hx
  change anGerm.val (locGerm y (IsLocalization.mk' (Ry y) p s)) ≠ 0 at hv
  rw [val_locGerm, div_ne_zero_iff] at hv
  have hp : p ∈ (mY y).primeCompl := fun h => hv.1 (RingHom.mem_ker.1 h)
  exact IsUnit.of_mul_eq_one _ (IsLocalization.mk'_mul_mk'_eq_one' p s hp)

/-! ### Taylor quotients of `R_y → anGerm n` -/

section Level

variable (y : Fin n → ℂ)

/-- The `R_y`-algebra structure on `anGerm n` from `locGerm y`. -/
abbrev algGerm : Algebra (Ry y) (anGerm n) := (locGerm y).toRingHom.toAlgebra

/-- The `R_y`-algebra structure on `anGermAt y` from `locAt y`. -/
abbrev algAt : Algebra (Ry y) (anGermAt y) := (locAt y).toRingHom.toAlgebra

lemma locGerm_mem_pow_iff (k : ℕ) (x : Ry y) :
    locGerm y x ∈ maximalIdeal (anGerm n) ^ k → x ∈ maximalIdeal (Ry y) ^ k := by
  intro hx
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (mY y).primeCompl x
  change locGerm y (IsLocalization.mk' (Ry y) p s) ∈ _ at hx
  change IsLocalization.mk' (Ry y) p s ∈ _
  have hspec := IsLocalization.mk'_spec (Ry y) p s
  have hp : polyGerm y p ∈ maximalIdeal (anGerm n) ^ k := by
    have := congrArg (locGerm y) hspec
    rw [map_mul, locGerm_algebraMap, locGerm_algebraMap] at this
    rw [← this]
    exact Ideal.mul_mem_right _ _ hx
  have hp' := mem_mY_pow_of_taylor y k ((mem_maximalIdeal_pow_iff_taylor k _).1 hp)
  have hmap : algebraMap _ (Ry y) p ∈ maximalIdeal (Ry y) ^ k := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (mY y) (Ry y), ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hp'
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ hmap

theorem levelMap_bijective (k : ℕ) :
    letI := algGerm y
    haveI : IsLocalHom (algebraMap (Ry y) (anGerm n)) := isLocalHom_locGerm y
    Function.Bijective (levelMap (Ry y) (anGerm n) k) := by
  let _ := algGerm y
  have : IsLocalHom (algebraMap (Ry y) (anGerm n)) := isLocalHom_locGerm y
  constructor
  · rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, levelMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact locGerm_mem_pow_iff y k x hz
  · intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    let p := (shiftEquiv y).symm (truncBelow k (taylor n g))
    refine ⟨Ideal.Quotient.mk _ (algebraMap _ (Ry y) p), ?_⟩
    rw [levelMap_mk, Ideal.Quotient.eq]
    change locGerm y (algebraMap _ (Ry y) p) - g ∈ _
    rw [locGerm_algebraMap, mem_maximalIdeal_pow_iff_taylor, map_sub, taylor_polyGerm,
      AlgEquiv.apply_symm_apply, ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (sub_truncBelow_mem k _)

/-- **Faithful flatness of `R_y → anGerm n`** (algebra structure from `locGerm y`). -/
theorem faithfullyFlat_locGerm :
    letI := algGerm y
    Module.FaithfullyFlat (Ry y) (anGerm n) := by
  let _ := algGerm y
  have : IsLocalHom (algebraMap (Ry y) (anGerm n)) := isLocalHom_locGerm y
  exact faithfullyFlat_of_bijective_quotientMap (levelMap_bijective y)

/-- The translation as an `R_y`-linear equivalence `anGermAt y ≃ₗ anGerm n`. -/
def transLinearEquiv :
    letI := algAt y
    letI := algGerm y
    anGermAt y ≃ₗ[Ry y] anGerm n :=
  letI := algAt y
  letI := algGerm y
  { (transEquiv y).toLinearEquiv.toAddEquiv with
    map_smul' := fun r a => by
      change transEquiv y (locAt y r * a) = locGerm y r * transEquiv y a
      rw [map_mul, transEquiv_locAt] }

/-- **Faithful flatness of `R_y → anGermAt y`**, for exactly the algebra structure
`(locAt y).toRingHom.toAlgebra`. -/
theorem faithfullyFlat_locAt :
    letI := algAt y
    Module.FaithfullyFlat (Ry y) (anGermAt y) := by
  letI := algAt y
  letI := algGerm y
  haveI := faithfullyFlat_locGerm y
  exact Module.FaithfullyFlat.of_linearEquiv (Ry y) (anGerm n) (transLinearEquiv y)

end Level

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra
