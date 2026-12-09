module

public import Mathlib.RingTheory.Noetherian.Defs
public import StableAdams.RingTheory.ConvergentPowerSeries.Eval
public import StableAdams.Analysis.Complex.Germ.AtOrigin
public import StableAdams.Analysis.Complex.Germ.AtPoint
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.RingTheory.ConvergentPowerSeries.Germ.Translation
public import StableAdams.RingTheory.ConvergentPowerSeries.Rueckert.Noetherian
public import StableAdams.RingTheory.ConvergentPowerSeries.OfAnalyticAt
public import StableAdams.RingTheory.ConvergentPowerSeries.EvalMul
public import StableAdams.RingTheory.ConvergentPowerSeries.Weierstrass.AnalyticFunction
public import StableAdams.RingTheory.ConvergentPowerSeries.Complex
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Convergent power series and the actual analytic germ ring

The evaluation map
`evalEquiv n : Analytic.Conv ℂ n ≃ₐ[ℂ] anGerm n`, `c ↦ germ of evalSeries c`, with inverse the
unique Taylor series (`taylor`), its commuting inclusion into `MvPowerSeries (Fin n) ℂ`, preservation of
constants and coordinate germs; hence `anGerm n` and every `anGermAt y` are Noetherian domains, for
every `n` (including `0`), by the Rückert basis theorem `Analytic.isNoetherianRing_conv`.
-/

noncomputable section

open Filter Topology MvPowerSeries

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

open StableAdams.EtaleHomotopyType.AnalyticLocal Analytic

variable {n : ℕ}

lemma convNorm_common {c d : MvPowerSeries (Fin n) ℂ} (hc : c ∈ Conv ℂ n) (hd : d ∈ Conv ℂ n) :
    ∃ ρ : Radius n, ConvNorm ρ c ≠ ⊤ ∧ ConvNorm ρ d ≠ ⊤ := by
  obtain ⟨ρ, hρ⟩ := hc
  obtain ⟨ρ', hρ'⟩ := hd
  exact ⟨ρ.min ρ', BanachSeries.mono (ρ.min_le_left ρ') hρ, BanachSeries.mono (ρ.min_le_right ρ') hρ'⟩

lemma eventually_polydisc (ρ : Radius n) :
    ∀ᶠ x : Fin n → ℂ in 𝓝 0, ∀ k, ‖x k‖ ≤ (ρ k : ℝ) :=
  (eventually_norm_sub_lt (0 : Fin n → ℂ) ρ).mono fun x hx k => by
    simpa using (hx k).le

lemma evalSeries_mul_eventually {c d : MvPowerSeries (Fin n) ℂ} (hc : c ∈ Conv ℂ n)
    (hd : d ∈ Conv ℂ n) :
    evalSeries (c * d) =ᶠ[𝓝 0] evalSeries c * evalSeries d := by
  obtain ⟨ρ, h1, h2⟩ := convNorm_common hc hd
  exact (eventually_polydisc ρ).mono fun x hx => evalSeries_mul h1 h2 hx

lemma evalSeries_add_eventually {c d : MvPowerSeries (Fin n) ℂ} (hc : c ∈ Conv ℂ n)
    (hd : d ∈ Conv ℂ n) :
    evalSeries (c + d) =ᶠ[𝓝 0] evalSeries c + evalSeries d := by
  obtain ⟨ρ, h1, h2⟩ := convNorm_common hc hd
  exact (eventually_polydisc ρ).mono fun x hx => evalSeries_add h1 h2 hx

lemma evalSeries_algebraMap (a : ℂ) (x : Fin n → ℂ) :
    evalSeries (algebraMap ℂ (MvPowerSeries (Fin n) ℂ) a) x = a := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ← MvPowerSeries.monomial_zero_eq_C_apply, evalSeries_monomial, monomialEval_zero, mul_one]

lemma evalSeries_X (i : Fin n) (x : Fin n → ℂ) :
    evalSeries (X i : MvPowerSeries (Fin n) ℂ) x = x i := by
  simpa using evalSeries_X_pow (K := ℂ) i 1 x

/-- The evaluation germ of a convergent series. -/
def evalGermConv (c : Conv ℂ n) : anGerm n :=
  anGerm.mk (evalSeries (c : MvPowerSeries (Fin n) ℂ)) (StableAdams.AlgebraicPermutativeCategories.ConvergentSeriesAnalyticity.analyticAt_evalSeries c.2)

/-- **Evaluation `Conv ℂ n →ₐ[ℂ] anGerm n`.** -/
def evalHom (n : ℕ) : Conv ℂ n →ₐ[ℂ] anGerm n where
  toFun := evalGermConv
  map_one' := by
    apply Subtype.ext
    exact Germ.coe_eq.2 (Eventually.of_forall fun x => evalSeries_one x)
  map_mul' c d := by
    apply Subtype.ext
    exact Germ.coe_eq.2 (evalSeries_mul_eventually c.2 d.2)
  map_zero' := by
    apply Subtype.ext
    refine Germ.coe_eq.2 (Eventually.of_forall fun x => ?_)
    simp [evalSeries]
  map_add' c d := by
    apply Subtype.ext
    exact Germ.coe_eq.2 (evalSeries_add_eventually c.2 d.2)
  commutes' a := by
    apply Subtype.ext
    exact Germ.coe_eq.2 (Eventually.of_forall fun x => evalSeries_algebraMap a x)

lemma evalHom_apply (c : Conv ℂ n) :
    ((evalHom n c : anGerm n) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((evalSeries (c : MvPowerSeries (Fin n) ℂ) : (Fin n → ℂ) → ℂ) : Germ _ ℂ) := rfl

theorem evalHom_injective : Function.Injective (evalHom n) := by
  intro c d h
  apply Subtype.ext
  exact eq_of_evalSeries_eventuallyEq c.2 d.2 (Germ.coe_eq.1 (congrArg Subtype.val h))

theorem evalHom_surjective : Function.Surjective (evalHom n) := by
  intro g
  obtain ⟨f, hf, hfg⟩ := g.2
  obtain ⟨c, hc, hfc⟩ := (StableAdams.AlgebraicPermutativeCategories.ConvergentSeriesAnalyticity.analyticAt_iff_conv f).1 hf
  refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
  rw [evalHom_apply, ← hfg]
  exact (Germ.coe_eq.2 hfc).symm

/-- **The evaluation/Taylor equivalence** `Conv ℂ n ≃ₐ[ℂ] anGerm n`. -/
def evalEquiv (n : ℕ) : Conv ℂ n ≃ₐ[ℂ] anGerm n :=
  AlgEquiv.ofBijective (evalHom n) ⟨evalHom_injective, evalHom_surjective⟩

lemma evalEquiv_apply (c : Conv ℂ n) : evalEquiv n c = evalHom n c := rfl

/-- **The Taylor map** `anGerm n →ₐ[ℂ] MvPowerSeries (Fin n) ℂ` (inverse of evaluation followed by the
inclusion). -/
def taylor (n : ℕ) : anGerm n →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  (Conv ℂ n).val.comp (evalEquiv n).symm.toAlgHom

/-- The Taylor series of `germ of evalSeries c` is `c`. -/
theorem taylor_evalHom (c : Conv ℂ n) : taylor n (evalHom n c) = c := by
  change (((evalEquiv n).symm (evalEquiv n c) : Conv ℂ n) : MvPowerSeries (Fin n) ℂ) = c
  rw [AlgEquiv.symm_apply_apply]

/-- A representative agrees near `0` with the evaluation of its Taylor series. -/
theorem eventuallyEq_evalSeries_taylor (g : anGerm n) :
    anGerm.rep g =ᶠ[𝓝 0] evalSeries (taylor n g) := by
  have h := congrArg Subtype.val ((evalEquiv n).apply_symm_apply g)
  rw [evalEquiv_apply, evalHom_apply, ← anGerm.rep_germ g] at h
  exact (Germ.coe_eq.1 h).symm

theorem taylor_injective : Function.Injective (taylor n) := by
  intro g h hgh
  apply (evalEquiv n).symm.injective
  exact Subtype.ext hgh

/-- Constants. -/
theorem taylor_algebraMap (a : ℂ) :
    taylor n (algebraMap ℂ (anGerm n) a) = algebraMap ℂ (MvPowerSeries (Fin n) ℂ) a :=
  (taylor n).commutes a

/-- Coordinate germs: the germ of `w ↦ w i` (`polyGerm 0 (X i)`) has Taylor series `X i`. -/
theorem taylor_polyGerm_X (i : Fin n) :
    taylor n (polyGerm 0 (MvPolynomial.X i)) = X i := by
  have hX : (X i : MvPowerSeries (Fin n) ℂ) ∈ Conv ℂ n := X_mem_conv i
  have : polyGerm 0 (MvPolynomial.X i) = evalHom n ⟨X i, hX⟩ := by
    apply Subtype.ext
    refine Germ.coe_eq.2 (Eventually.of_forall fun x => ?_)
    simp [evalSeries_X]
  rw [this, taylor_evalHom]

/-! ### Noetherian domains -/

instance : IsDomain (MvPowerSeries (Fin n) ℂ) := NoZeroDivisors.to_isDomain _

instance anGerm_isDomain : IsDomain (anGerm n) :=
  Function.Injective.isDomain (taylor n).toRingHom taylor_injective

instance anGerm_isNoetherianRing : IsNoetherianRing (anGerm n) :=
  isNoetherianRing_of_ringEquiv (Conv ℂ n) (evalEquiv n).toRingEquiv

instance anGermAt_isDomain (y : Fin n → ℂ) : IsDomain (anGermAt y) :=
  Function.Injective.isDomain (transEquiv y).toRingEquiv.toRingHom (transEquiv y).injective

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra
