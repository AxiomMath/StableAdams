module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.Domain
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.BirationalExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalization of a reduced algebra


Let `A` be a reduced `ℂ`-algebra of finite type with minimal primes `P`.

* `Comp P = A ⧸ P` (a domain) and `NormComp P` its normalization;
* **`exists_sep_minimal`**: some `c` lies in every minimal prime but `P`, and not in `P`;
* **`reduced_normalization`**: if `G₀ : ℂ[x] → A` is finite and stays injective on every component, then
  `φ : A → Π_P NormComp P` is injective and finite, a conductor element `δ ∈ A` (`φ δ · Π ⊆ φ A`) has `φ δ` a
  nonzerodivisor, `φ (G₀ f)` is a nonzerodivisor for `f ≠ 0`, and some nonzero `e ∈ ℂ[x]` has
  `y (G₀ e) ≠ 0 → y δ ≠ 0` at every point `y` of `A`.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A component of `A`. -/
abbrev Comp (P : minimalPrimes A) : Type := A ⧸ P.1

instance (P : minimalPrimes A) : P.1.IsPrime := Ideal.IsMinimalPrime.isPrime P.2

/-- The normalization of a component. -/
abbrev NormComp (P : minimalPrimes A) : Type := integralClosure (Comp P) (FractionRing (Comp P))

omit [Algebra ℂ A] in
/-- **Separating minimal primes.** -/
theorem exists_sep_minimal [IsNoetherianRing A] (P : minimalPrimes A) :
    ∃ c : A, c ∉ P.1 ∧ ∀ Q : minimalPrimes A, Q ≠ P → c ∈ Q.1 := by
  classical
  have : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  by_contra hcon
  push Not at hcon
  have hle : (Finset.univ.erase P).inf (fun Q : minimalPrimes A => Q.1) ≤ P.1 := by
    intro c hc
    by_contra hcP
    obtain ⟨Q, hQP, hcQ⟩ := hcon c hcP
    exact hcQ ((Submodule.mem_finsetInf.1 hc) Q (Finset.mem_erase.2 ⟨hQP, Finset.mem_univ _⟩))
  obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' (inferInstance : P.1.IsPrime)).1 hle
  have hPQ : P.1 ≤ Q.1 := P.2.2 ⟨inferInstance, bot_le⟩ hQP
  exact (Finset.mem_erase.1 hQ).1 (Subtype.ext (le_antisymm hQP hPQ))

/-- The component projection followed by normalization. -/
def normMap (P : minimalPrimes A) : A →ₐ[ℂ] NormComp P :=
  (IsScalarTower.toAlgHom ℂ (Comp P) (NormComp P)).comp (Ideal.Quotient.mkₐ ℂ P.1)

omit [Algebra ℂ A] in
lemma normIncl_injective (P : minimalPrimes A) :
    Function.Injective (algebraMap (Comp P) (NormComp P)) := by
  intro a b hab
  have h1 := congrArg (fun y : NormComp P => (y : FractionRing (Comp P))) hab
  exact IsFractionRing.injective (Comp P) (FractionRing (Comp P)) h1

instance (P : minimalPrimes A) : IsIntegrallyClosed (NormComp P) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing (Comp P))

/-- The normalization map of a reduced algebra. -/
def redNorm : A →ₐ[ℂ] (∀ P : minimalPrimes A, NormComp P) := AlgHom.pi fun P => normMap P

lemma redNorm_apply (a : A) (P : minimalPrimes A) :
    redNorm a P = algebraMap (Comp P) (NormComp P) (Ideal.Quotient.mk P.1 a) := rfl

lemma mem_nonZeroDivisors_pi {ι : Type} (B : ι → Type) [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)]
    {w : ∀ i, B i} (hw : ∀ i, w i ≠ 0) : w ∈ nonZeroDivisors (∀ i, B i) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => funext fun i => ?_, fun x hx => funext fun i => ?_⟩
  · exact (mul_eq_zero.1 (congrFun hx i)).resolve_left (hw i)
  · exact (mul_eq_zero.1 (congrFun hx i)).resolve_right (hw i)

/-- **The normalization of a reduced algebra.** -/
theorem reduced_normalization [IsReduced A] [Algebra.FiniteType ℂ A] {m : ℕ}
    (G₀ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) (hG₀ : (G₀ : MvPolynomial (Fin m) ℂ →+* A).Finite)
    (hdom : ∀ P : minimalPrimes A, Function.Injective ((Ideal.Quotient.mkₐ ℂ P.1).comp G₀)) :
    Function.Injective (redNorm (A := A)) ∧
      ((redNorm (A := A) : A →ₐ[ℂ] _) : A →+* ∀ P : minimalPrimes A, NormComp P).Finite ∧
      (∀ P : minimalPrimes A, Module.Finite (Comp P) (NormComp P)) ∧
      (∀ f : MvPolynomial (Fin m) ℂ, f ≠ 0 → redNorm (G₀ f) ∈ nonZeroDivisors (∀ P : minimalPrimes A, NormComp P)) ∧
      ∃ δ : A, redNorm δ ∈ nonZeroDivisors (∀ P : minimalPrimes A, NormComp P) ∧
        (∀ b, ∃ a, redNorm a = redNorm δ * b) ∧
        ∃ e : MvPolynomial (Fin m) ℂ, e ≠ 0 ∧ ∀ y : AffPt A, y (G₀ e) ≠ 0 → y δ ≠ 0 := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  let GP : ∀ P : minimalPrimes A, MvPolynomial (Fin m) ℂ →ₐ[ℂ] Comp P :=
    fun P => (Ideal.Quotient.mkₐ ℂ P.1).comp G₀
  have hGP : ∀ P : minimalPrimes A, ((GP P : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Comp P) :
      MvPolynomial (Fin m) ℂ →+* Comp P).Finite := fun P =>
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hG₀
  have hfinB : ∀ P : minimalPrimes A, Module.Finite (Comp P) (NormComp P) := fun P =>
    normalization_finite (GP P) (hdom P) (hGP P)
  -- injectivity
  have hinj : Function.Injective (redNorm (A := A)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : a ∈ sInf (minimalPrimes A) := by
      rw [Ideal.mem_sInf]
      intro P hP
      have h1 := congrFun ha ⟨P, hP⟩
      rw [redNorm_apply, Pi.zero_apply] at h1
      have h2 : Ideal.Quotient.mk P a = 0 :=
        normIncl_injective ⟨P, hP⟩ (h1.trans (map_zero _).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.1 h2
    have : sInf (minimalPrimes A) = nilradical A := Ideal.sInf_minimalPrimes
    rw [this, mem_nilradical] at hmem
    exact hmem.eq_zero
  -- finiteness
  have hfin : ((redNorm (A := A) : A →ₐ[ℂ] _) : A →+* ∀ P : minimalPrimes A, NormComp P).Finite := by
    let _ : ∀ P : minimalPrimes A, Algebra A (NormComp P) := fun P => (normMap P : A →+* NormComp P).toAlgebra
    have hc : ∀ P : minimalPrimes A, Module.Finite A (NormComp P) := fun P => by
      have := hfinB P
      have h1 : ((normMap P : A →ₐ[ℂ] NormComp P) : A →+* NormComp P).Finite :=
        RingHom.Finite.comp (RingHom.finite_algebraMap.2 (hfinB P))
          (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
      exact h1
    have := Module.Finite.pi (R := A) (M := fun P : minimalPrimes A => NormComp P)
    exact this
  -- nonzerodivisors from the base
  have hGnz : ∀ f : MvPolynomial (Fin m) ℂ, f ≠ 0 →
      redNorm (G₀ f) ∈ nonZeroDivisors (∀ P : minimalPrimes A, NormComp P) := fun f hf =>
    mem_nonZeroDivisors_pi _ fun P => by
      rw [redNorm_apply]
      intro h0
      have h1 : Ideal.Quotient.mk P.1 (G₀ f) = 0 := normIncl_injective P (h0.trans (map_zero _).symm)
      exact hf (hdom P (h1.trans (map_zero (GP P)).symm))
  -- the conductor
  choose c hcP hcQ using fun P : minimalPrimes A => exists_sep_minimal P
  choose d hd hdc using fun P : minimalPrimes A => (by
    have := hfinB P
    exact exists_conductor (A := Comp P))
  choose dt hdt using fun P : minimalPrimes A => Ideal.Quotient.mk_surjective (d P)
  let δ : A := ∑ P, c P * dt P
  have hδP : ∀ P : minimalPrimes A, Ideal.Quotient.mk P.1 δ = Ideal.Quotient.mk P.1 (c P) * d P := by
    intro P
    rw [map_sum, Finset.sum_eq_single P]
    · rw [map_mul, hdt]
    · intro Q _ hQP
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hcQ Q P (Ne.symm hQP)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ P) h
  have hcne : ∀ P : minimalPrimes A, Ideal.Quotient.mk P.1 (c P) ≠ 0 := fun P h =>
    hcP P (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hδne : ∀ P : minimalPrimes A, Ideal.Quotient.mk P.1 δ ≠ 0 := fun P => by
    rw [hδP]; exact mul_ne_zero (hcne P) (hd P)
  refine ⟨hinj, hfin, hfinB, hGnz, δ, mem_nonZeroDivisors_pi _ fun P => ?_, fun b => ?_, ?_⟩
  · rw [redNorm_apply]
    intro h0
    exact hδne P (normIncl_injective P (h0.trans (map_zero _).symm))
  · choose a' ha' using fun P : minimalPrimes A => hdc P (b P).1 (b P).2
    choose aa haa using fun P : minimalPrimes A => Ideal.Quotient.mk_surjective (a' P)
    refine ⟨∑ P, c P * aa P, funext fun Q => ?_⟩
    rw [redNorm_apply, Pi.mul_apply, redNorm_apply, hδP, map_sum, Finset.sum_eq_single Q]
    · rw [map_mul, haa, map_mul, map_mul, mul_assoc]
      congr 1
      exact Subtype.ext (ha' Q)
    · intro P _ hPQ
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hcQ P Q (Ne.symm hPQ)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ Q) h
  · choose e he0 hde using fun P : minimalPrimes A => exists_dvd_poly (GP P) (hGP P) (hδne P)
    refine ⟨∏ P, e P, Finset.prod_ne_zero_iff.2 fun P _ => he0 P, fun y hy => ?_⟩
    have hker : (RingHom.ker (y : A →+* ℂ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (y : A →+* ℂ)) bot_le
    let PP : minimalPrimes A := ⟨P, hPmin⟩
    let yb : Comp PP →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P y fun a ha => hPle ha
    have hyb : ∀ a, yb (Ideal.Quotient.mk P a) = y a := fun a => rfl
    have hyeP : y (G₀ (e PP)) ≠ 0 := by
      intro h0
      apply hy
      rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ PP) h0]
    obtain ⟨k, hk⟩ := hde PP
    intro h0
    apply hyeP
    rw [← hyb]
    show yb (GP PP (e PP)) = 0
    rw [hk, map_mul, show yb (Ideal.Quotient.mk P δ) = 0 from h0, zero_mul]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
