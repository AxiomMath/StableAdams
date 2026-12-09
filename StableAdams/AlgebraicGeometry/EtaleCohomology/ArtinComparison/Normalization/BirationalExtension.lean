module

public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.SimpleRing.Principal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Conductor elements of an extension of `ℂ`-algebras

Let `φ : A → B` be a map of `ℂ`-algebras and `d ∈ A` a conductor element (`φ d · B ⊆ φ A`,
`exists_conductor`).

* **`exists_dvd_poly`**: if `A` is a domain and `G : ℂ[x₁, …, x_m] → A` is finite, every `d ≠ 0` in
  `A` divides `G e` for some nonzero `e ∈ ℂ[x]` (`Ideal.comap_ne_bot_of_integral_mem`);
* **`comap_injOn_conductor`**: points of `B` with the same image in `A` agree where `φ d` does not
  vanish.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {m : ℕ}

/-- **Every nonzero element divides a nonzero polynomial.** -/
theorem exists_dvd_poly [IsDomain A] (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin m) ℂ →+* A).Finite) {d : A} (hd : d ≠ 0) :
    ∃ e : MvPolynomial (Fin m) ℂ, e ≠ 0 ∧ d ∣ G e := by
  let _ : Algebra (MvPolynomial (Fin m) ℂ) A := (G : MvPolynomial (Fin m) ℂ →+* A).toAlgebra
  have hint : IsIntegral (MvPolynomial (Fin m) ℂ) d := hG.to_isIntegral d
  have h := Ideal.comap_ne_bot_of_integral_mem hd (Ideal.mem_span_singleton_self d) hint
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨e, he0, Ideal.mem_span_singleton.1 he⟩

/-- **Injectivity of the normalization map away from the conductor.** -/
theorem comap_injOn_conductor (φ : A →ₐ[ℂ] B) {d : A} (hcond : ∀ b, ∃ a, φ a = φ d * b)
    {x x' : AffPt B} (hxx : comap φ x = comap φ x') (hx : x (φ d) ≠ 0) : x = x' := by
  have hA : ∀ a, x (φ a) = x' (φ a) := fun a => by
    have := congrArg (fun χ : AffPt A => χ a) hxx
    simpa using this
  refine AlgHom.ext fun b => ?_
  obtain ⟨a, ha⟩ := hcond b
  have h1 := hA a
  rw [ha, map_mul, map_mul, hA d] at h1
  exact mul_left_cancel₀ (by rwa [← hA d]) h1

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
