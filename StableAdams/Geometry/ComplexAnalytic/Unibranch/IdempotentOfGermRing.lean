module

public import Mathlib.RingTheory.Flat.Basic
public import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermTensorIdempotent
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermDomain
import StableAdams.RingTheory.Unibranch.IdempotentFlatSquarefree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `AnalyticIdem` from three properties of the analytic germ ring

**`analyticIdem_of_germRing`**: the premise `AnalyticLocal.AnalyticIdem` of
`normalUnibranch_of_analyticIdem` holds when, for every `y₀ ∈ ℂⁿ`:
* (α) `anGermAt y₀` is a UFD;
* (β) it is flat over `ℂ[y]` via `polyAt y₀`;
* (δ) prime polynomials stay squarefree in it.

That it is a domain and that `polyAt` is injective are proved (`GermDomain`). The algebra is
`exists_smul_eq_of_flat_squarefree`, transported along `B ⊗ O ≃ O ⊗ B`.
-/

noncomputable section

open TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace AnalyticNormal

open AnalyticLocal

/-- The three analytic properties of the germ ring used by the analytic normality argument. -/
structure GermRingInputs : Prop where
  ufd : ∀ (n : ℕ) (y₀ : Fin n → ℂ), UniqueFactorizationMonoid (anGermAt y₀)
  flat : ∀ (n : ℕ) (y₀ : Fin n → ℂ),
    letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
    Module.Flat (MvPolynomial (Fin n) ℂ) (anGermAt y₀)
  squarefree : ∀ (n : ℕ) (y₀ : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ), Prime f →
    Squarefree (polyAt y₀ f)

set_option maxHeartbeats 1600000 in
/-- **`AnalyticIdem` from the germ ring inputs.** -/
theorem analyticIdem_of_germRing (h : GermRingInputs) : AnalyticIdem := by
  intro n B _ _ _ _ _ g hg hgf y₀
  letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
  intro r hr s hs
  set P := MvPolynomial (Fin n) ℂ
  haveI : IsScalarTower ℂ P B := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  haveI : Module.Finite P B := hgf
  haveI : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).2 hg
  haveI := h.ufd n y₀
  haveI := h.flat n y₀
  have hinjO : Function.Injective (algebraMap P (anGermAt y₀)) := polyAt_injective y₀
  have hsq : ∀ f : P, Prime f → Squarefree (algebraMap P (anGermAt y₀) f) :=
    h.squarefree n y₀
  -- swap the tensor factors
  let σ := Algebra.TensorProduct.comm P B (anGermAt y₀)
  have hσr : σ ((1 : B) ⊗ₜ[P] r) = r • (1 : anGermAt y₀ ⊗[P] B) := by
    rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  have hσmul : ∀ z : B ⊗[P] anGermAt y₀, σ ((1 : B) ⊗ₜ[P] r * z) = r • σ z := by
    intro z
    rw [map_mul, hσr, smul_mul_assoc, one_mul]
  have hs' : σ s * σ s = r • σ s := by rw [← map_mul, hs, hσmul]
  obtain ⟨e', he'⟩ := exists_smul_eq_of_flat_squarefree (A := P) (B := B) hinjO hsq hr hs'
  refine ⟨σ.symm e', σ.injective ?_⟩
  rw [hσmul, AlgEquiv.apply_symm_apply, he']

end AnalyticNormal

end StableAdams.EtaleHomotopyType
