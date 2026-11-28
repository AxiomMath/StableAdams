module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.RingTheory.Flat.Basic
public import StableAdams.Analysis.Complex.Germ.AtPoint
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermTensorIdempotent
import StableAdams.Analysis.Complex.Germ.AtOrigin
import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermDomain
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Prime polynomials stay squarefree in the analytic germ ring (given UFD and flatness)

* `fderiv_eval_single`: the directional derivative of `y ↦ p(y)` along `eⱼ` is `∂ⱼ p`.
* `not_dvd_and_dvd_of_flat`: for a flat `A`-algebra `O`, a prime `f` of `A` and `g` with `f ∤ g`,
  no prime of `O` divides both `f` and `g`. Multiplication by `g` is injective on `A/(f)`, hence on
  `O/(f)`.
* `dvd_polyAt_pderiv_of_mul_self_dvd`: `q² ∣ f` in `anGermAt y₀` implies `q ∣ ∂ⱼ f`.
-/

noncomputable section

open Filter Topology TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

open AnalyticLocal

variable {n : ℕ}

/-- **Directional derivatives of polynomial functions.** -/
theorem fderiv_eval_single (p : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) (j : Fin n) :
    fderiv ℂ (fun y => MvPolynomial.eval y p) y (Pi.single j 1) =
      MvPolynomial.eval y (MvPolynomial.pderiv j p) := by
  classical
  have hdiff : ∀ (q : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ),
      DifferentiableAt ℂ (fun y => MvPolynomial.eval y q) z := fun q z => by
    have := (analyticAt_mvPolynomial_eval q 0 z).differentiableAt
    simpa using this
  induction p using MvPolynomial.induction_on generalizing y with
  | C a => simp
  | add p q hp hq =>
    have : (fun y => MvPolynomial.eval y (p + q)) =
        (fun y => MvPolynomial.eval y p) + fun y => MvPolynomial.eval y q := by
      funext y; simp
    rw [this, fderiv_add (hdiff p y) (hdiff q y), add_apply, hp, hq, map_add,
      map_add]
  | mul_X p i hp =>
    have : (fun y => MvPolynomial.eval y (p * MvPolynomial.X i)) =
        fun y => MvPolynomial.eval y p * y i := by
      funext y; simp
    have hproj : fderiv ℂ (fun f : Fin n → ℂ => f i) y = ContinuousLinearMap.proj i :=
      (hasFDerivAt_apply i y).fderiv
    rw [this, fderiv_fun_mul (hdiff p y) (differentiableAt_apply i y), hproj]
    simp only [add_apply, smul_apply, smul_eq_mul, hp,
      ContinuousLinearMap.proj_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
      map_mul, MvPolynomial.eval_X]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [Pi.single_apply, hij, Ne.symm hij]; ring

/-- **Coprimality survives flat base change.** -/
theorem not_dvd_and_dvd_of_flat {A O : Type*} [CommRing A] [CommRing O] [IsDomain O] [Algebra A O]
    [Module.Flat A O] (hinj : Function.Injective (algebraMap A O)) {f g : A} (hf : Prime f)
    (hfg : ¬ f ∣ g) {q : O} (hq : ¬ IsUnit q) (h1 : q ∣ algebraMap A O f)
    (h2 : q ∣ algebraMap A O g) : False := by
  classical
  set I := Ideal.span {f}
  -- multiplication by `g` on `A ⧸ (f)`
  let μ : (A ⧸ I) →ₗ[A] (A ⧸ I) := LinearMap.lsmul A (A ⧸ I) g
  have hμ : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have : g * a ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      have := hz
      simpa [μ, Algebra.smul_def] using this
    rw [Ideal.mem_span_singleton] at this
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton.2 ((hf.dvd_or_dvd this).resolve_left hfg))
  have hμO := Module.Flat.lTensor_preserves_injective_linearMap (M := O) μ hμ
  let ψ : O → O ⊗[A] (A ⧸ I) := fun o => o ⊗ₜ[A] (1 : A ⧸ I)
  have hψg : ∀ o, ψ (algebraMap A O g * o) = μ.lTensor O (ψ o) := fun o => by
    simp only [ψ, LinearMap.lTensor_tmul, μ, LinearMap.lsmul_apply]
    rw [← Algebra.smul_def, TensorProduct.smul_tmul]
  have hψf : ∀ o, ψ (algebraMap A O f * o) = 0 := fun o => by
    simp only [ψ]
    rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have : algebraMap A (A ⧸ I) f = 0 := by
      rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self f
    rw [this, TensorProduct.tmul_zero]
  have hψ0 : ∀ o, ψ o = 0 → ∃ c : O, o = algebraMap A O f * c := by
    intro o ho
    have hex : Function.Exact (LinearMap.lsmul A A f) (Submodule.mkQ I) := by
      intro a
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
      simp [mul_comm]
    have hexT := lTensor_exact O hex (Submodule.mkQ_surjective I)
    have h1 : (Submodule.mkQ I).lTensor O (o ⊗ₜ[A] (1 : A)) = 0 := ho
    obtain ⟨z, hz⟩ := (hexT _).1 h1
    have hrid : ∀ w : O ⊗[A] A, TensorProduct.rid A O ((LinearMap.lsmul A A f).lTensor O w) =
        algebraMap A O f * TensorProduct.rid A O w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul o' a => simp [Algebra.smul_def, mul_left_comm, mul_comm]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
    refine ⟨TensorProduct.rid A O z, ?_⟩
    have h2 := congrArg (TensorProduct.rid A O) hz
    rw [TensorProduct.rid_tmul, one_smul, hrid] at h2
    exact h2.symm
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hga : algebraMap A O g * a = algebraMap A O f * b := by rw [hb, ha]; ring
  have hψa : ψ a = 0 := hμO (by rw [← hψg, hga, hψf, map_zero])
  obtain ⟨c, hc⟩ := hψ0 a hψa
  have hf0 : algebraMap A O f ≠ 0 := (map_ne_zero_iff _ hinj).2 hf.ne_zero
  have ha0 : a ≠ 0 := by rintro rfl; rw [mul_zero] at ha; exact hf0 ha
  have h3 : a * (q * c - 1) = 0 := by
    have : a = q * a * c := by
      calc a = algebraMap A O f * c := hc
        _ = q * a * c := by rw [ha]
    linear_combination (-1 : O) * this
  have h4 : q * c = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left ha0)
  exact hq (isUnit_iff_exists_inv.2 ⟨c, h4⟩)

/-- The directional derivative along `eⱼ`. -/
def dirDeriv (j : Fin n) (F : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  fun y => fderiv ℂ F y (Pi.single j 1)

lemma analyticAt_dirDeriv (j : Fin n) {F : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hF : AnalyticAt ℂ F y) : AnalyticAt ℂ (dirDeriv j F) y := by
  have := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j (1 : ℂ))).analyticAt
    (fderiv ℂ F y)).comp hF.fderiv
  exact this

lemma dirDeriv_mul (j : Fin n) {F G : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hF : DifferentiableAt ℂ F y) (hG : DifferentiableAt ℂ G y) :
    dirDeriv j (fun z => F z * G z) y = dirDeriv j F y * G y + F y * dirDeriv j G y := by
  simp only [dirDeriv]
  rw [fderiv_fun_mul hF hG, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Squares dividing a polynomial divide its partial derivatives once.** -/
theorem dvd_polyAt_pderiv_of_mul_self_dvd {y₀ : Fin n → ℂ} {f : MvPolynomial (Fin n) ℂ}
    {q : anGermAt y₀} (h : q * q ∣ polyAt y₀ f) (j : Fin n) :
    q ∣ polyAt y₀ (MvPolynomial.pderiv j f) := by
  obtain ⟨k, hk⟩ := h
  set rq := anGermAt.rep q
  set rk := anGermAt.rep k
  have hq := anGermAt.rep_analyticAt q
  have hk' := anGermAt.rep_analyticAt k
  -- the functions agree near `y₀`
  have hEq : (fun y => MvPolynomial.eval y f) =ᶠ[𝓝 y₀] fun y => rq y * rq y * rk y := by
    have h1 : ((fun y => MvPolynomial.eval y f : (Fin n → ℂ) → ℂ) : Germ (𝓝 y₀) ℂ) =
        ((polyAt y₀ f : anGermAt y₀) : Germ (𝓝 y₀) ℂ) := rfl
    have h2 : ((fun y => rq y * rq y * rk y : (Fin n → ℂ) → ℂ) : Germ (𝓝 y₀) ℂ) =
        ((q * q * k : anGermAt y₀) : Germ (𝓝 y₀) ℂ) := by
      change ((rq * rq * rk : (Fin n → ℂ) → ℂ) : Germ (𝓝 y₀) ℂ) = _
      rw [Germ.coe_mul, Germ.coe_mul, anGermAt.rep_germ, anGermAt.rep_germ]; rfl
    exact Germ.coe_eq.1 (h1.trans (hk ▸ h2.symm))
  set m : (Fin n → ℂ) → ℂ := fun y => 2 * dirDeriv j rq y * rk y + rq y * dirDeriv j rk y
  have hm : AnalyticAt ℂ m y₀ :=
    ((analyticAt_const.mul (analyticAt_dirDeriv j hq)).mul hk').add
      (hq.mul (analyticAt_dirDeriv j hk'))
  refine ⟨anGermAt.mk m hm, Subtype.ext ?_⟩
  change ((fun y => MvPolynomial.eval y (MvPolynomial.pderiv j f) : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 y₀) ℂ) = ((q : Germ (𝓝 y₀) ℂ) * (m : Germ (𝓝 y₀) ℂ))
  rw [← anGermAt.rep_germ q, ← Germ.coe_mul]
  refine Germ.coe_eq.2 ?_
  filter_upwards [hEq.eventuallyEq_nhds, hq.eventually_analyticAt, hk'.eventually_analyticAt]
    with y hy hqy hky
  rw [← fderiv_eval_single]
  change dirDeriv j (fun y => MvPolynomial.eval y f) y = _
  have hd : dirDeriv j (fun y => MvPolynomial.eval y f) y =
      dirDeriv j (fun y => rq y * rq y * rk y) y := by
    simp only [dirDeriv]; rw [hy.fderiv_eq]
  have hd1 := dirDeriv_mul j (F := fun z => rq z * rq z) (G := rk) (y := y)
    (hqy.differentiableAt.mul hqy.differentiableAt) hky.differentiableAt
  have hd2 := dirDeriv_mul j (F := rq) (G := rq) (y := y) hqy.differentiableAt
    hqy.differentiableAt
  rw [hd, hd1, hd2]
  simp only [Pi.mul_apply, m]
  ring

/-- **A partial derivative not divisible by a prime polynomial.** -/
theorem exists_not_dvd_pderiv {f : MvPolynomial (Fin n) ℂ} (hf : Prime f) :
    ∃ j : Fin n, ¬ f ∣ MvPolynomial.pderiv j f := by
  classical
  -- a monomial of positive degree in `f`
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ f.support, m ≠ 0 := by
    by_contra h
    push Not at h
    apply hf.not_isUnit
    have hf' : f = MvPolynomial.C (f.coeff 0) := by
      ext m
      rw [MvPolynomial.coeff_C]
      by_cases hm : m = 0
      · rw [ite_eq_left hm.symm, hm]
      · rw [ite_eq_right (Ne.symm hm)]
        by_contra hc
        exact hm (h m (MvPolynomial.mem_support_iff.2 hc))
    have hc0 : f.coeff 0 ≠ 0 := by
      intro h0; apply hf.ne_zero; rw [hf', h0, map_zero]
    rw [hf']
    exact (isUnit_iff_ne_zero.2 hc0).map MvPolynomial.C
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
  refine ⟨i, fun hdvd => ?_⟩
  set d := MvPolynomial.pderiv i f
  -- `d ≠ 0`
  have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext k
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hk]
  have hd0 : d ≠ 0 := by
    intro h0
    have := MvPolynomial.coeff_pderiv (i := i) f (m - Finsupp.single i 1)
    rw [hm', ← show d = MvPolynomial.pderiv i f from rfl, h0, MvPolynomial.coeff_zero] at this
    have hc : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
    have hn : (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) : ℂ) + 1 ≠ 0 := by
      have : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by simp; omega
      rw [show (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) : ℂ) + 1 = ((m i : ℕ) : ℂ) by
        rw [← this]; push_cast; ring]
      exact Nat.cast_ne_zero.2 hi
    exact mul_ne_zero hc hn this.symm
  -- `deg d < deg f`
  have hdeg : d.totalDegree < f.totalDegree := by
    have hpos : 0 < f.totalDegree := by
      have h0 := MvPolynomial.le_totalDegree hm
      have h1 : 0 < Finsupp.degree m :=
        Nat.pos_of_ne_zero fun h => hm0 ((Finsupp.degree_eq_zero_iff m).1 h)
      change Finsupp.degree m ≤ _ at h0
      omega
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
    intro m' hm'd
    have hc := MvPolynomial.mem_support_iff.1 hm'd
    rw [MvPolynomial.coeff_pderiv] at hc
    have hs : m' + Finsupp.single i 1 ∈ f.support :=
      MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hc)
    have h0 := MvPolynomial.le_totalDegree hs
    change Finsupp.degree (m' + Finsupp.single i 1) ≤ _ at h0
    rw [map_add, Finsupp.degree_single] at h0
    change Finsupp.degree m' < _
    omega
  obtain ⟨h, hh⟩ := hdvd
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hd0 hh
  have := MvPolynomial.totalDegree_mul_of_isDomain hf.ne_zero hh0
  rw [← hh] at this
  omega

/-- **Prime polynomials stay squarefree in a UFD germ ring that is flat over `ℂ[y]`.** -/
theorem squarefree_polyAt_of_ufd_flat (y₀ : Fin n → ℂ) [UniqueFactorizationMonoid (anGermAt y₀)]
    (hflat : letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) :=
        (polyAt y₀).toRingHom.toAlgebra
      Module.Flat (MvPolynomial (Fin n) ℂ) (anGermAt y₀))
    {f : MvPolynomial (Fin n) ℂ} (hf : Prime f) : Squarefree (polyAt y₀ f) := by
  letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
  haveI := hflat
  intro h hh
  by_contra hu
  have hf0 : polyAt y₀ f ≠ 0 := (map_ne_zero_iff _ (polyAt_injective y₀)).2 hf.ne_zero
  have h0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_dvd_iff] at hh
    exact hf0 hh
  obtain ⟨q, hq, hqh⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
  have hqq : q * q ∣ polyAt y₀ f := (mul_dvd_mul hqh hqh).trans hh
  obtain ⟨j, hj⟩ := exists_not_dvd_pderiv hf
  exact not_dvd_and_dvd_of_flat (A := MvPolynomial (Fin n) ℂ) (O := anGermAt y₀)
    (polyAt_injective y₀) hf hj hq.not_isUnit (dvd_trans (dvd_mul_right q q) hqq)
    (dvd_polyAt_pderiv_of_mul_self_dvd hqq j)

end AnalyticNormal

end StableAdams.EtaleHomotopyType
