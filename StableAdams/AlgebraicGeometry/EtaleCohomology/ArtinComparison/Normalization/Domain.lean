module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalization of a finite-type complex domain


* **`normalization_finite`**: if a domain `A` is finite over a polynomial ring `ℂ[x₁, …, x_s]` through an injective
  map (a Noether normalization), its normalization `integralClosure A (Frac A)` is a finite `A`-module (finiteness
  of integral closure for the integrally closed Noetherian `ℂ[x]` in the separable extension `Frac A`);
* **`exists_conductor`**: hence some `d ≠ 0` in `A` multiplies the normalization into `A`: `A[1/d]` is normal.
-/

noncomputable section

open scoped nonZeroDivisors

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]

attribute [local instance] FractionRing.liftAlgebra in
/-- **The normalization is finite.** -/
theorem normalization_finite {s : ℕ} (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A) (hinj : Function.Injective g)
    (hfin : (g : MvPolynomial (Fin s) ℂ →+* A).Finite) :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  let R := MvPolynomial (Fin s) ℂ
  let L := FractionRing A
  let _ : Algebra R A := (g : R →+* A).toAlgebra
  have : Module.Finite R A := hfin
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hinj
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have : Algebra.IsSeparable (FractionRing R) L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hC : Module.Finite R (integralClosure R L) :=
    IsIntegralClosure.finite R (FractionRing R) L (integralClosure R L)
  have heq : (integralClosure A L).restrictScalars R = integralClosure R L := by
    ext x
    simp only [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact ⟨fun h => isIntegral_trans x h, fun h => h.tower_top⟩
  have : Module.Finite R (integralClosure A L) :=
    Module.Finite.equiv (Subalgebra.equivOfEq _ _ heq).symm.toLinearEquiv
  exact Module.Finite.of_restrictScalars_finite R A _

omit [Algebra ℂ A] in
/-- **A conductor element.** -/
theorem exists_conductor [Module.Finite A (integralClosure A (FractionRing A))] :
    ∃ d : A, d ≠ 0 ∧ ∀ y ∈ integralClosure A (FractionRing A),
      ∃ a : A, algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) d * y := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A (FractionRing A))
  obtain ⟨⟨d, hd⟩, hdS⟩ := IsLocalization.exist_integer_multiples_of_finset (A⁰)
    (S.image (fun y : integralClosure A (FractionRing A) => (y : FractionRing A)))
  have key : ∀ z : integralClosure A (FractionRing A),
      ∃ a : A, algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) d * z := by
    intro z
    have hmem : z ∈ Submodule.span A (S : Set (integralClosure A (FractionRing A))) := by
      rw [hS]; trivial
    induction hmem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha⟩ := hdS _ (Finset.mem_image_of_mem _ hz)
      exact ⟨a, by rw [ha, Algebra.smul_def]⟩
    | zero => exact ⟨0, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, ha, hb, Subalgebra.coe_add, mul_add]⟩
    | smul r z _ hz =>
      obtain ⟨a, ha⟩ := hz
      refine ⟨r * a, ?_⟩
      rw [map_mul, ha, Subalgebra.coe_smul, Algebra.smul_def]
      ring
  exact ⟨d, nonZeroDivisors.ne_zero hd, fun y hy => key ⟨y, hy⟩⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
