/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.RootSetCovering
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.Tactic.Polynomial.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Separable models of hypersurfaces in the curve coordinate

For a nonzero `e ∈ ℂ[x₀, y]` (curve coordinate `x₀`, base `y`), `hyperD_disc_data` gives multisection data
over `{lc_{x₀} · discX ≠ 0}`. When `e` is not reduced in `x₀`, its own discriminant is `0`. This file replaces `e` by
a separable model:

* **`exists_sep_model`**: there are `K ∈ ℂ[x₀, y]` and a base polynomial `b ≠ 0` with `lc_{x₀}(K) · discX K ≠ 0` and
  `V(e) ⊆ V(b · K)`.

Construction: over the fraction field `F` of the base `ℂ[y]`, take the radical `g` of `e` in `F[x₀]`. It is
squarefree, hence separable since `F` is perfect. Clear denominators to get `K` with `K = β · g` over `F` (Mathlib
`IsLocalization.integerNormalization`). The `x₀`-discriminant of `K` maps to a nonzero discriminant over `F`. Since
`e ∣ g^n` over `F`, clearing the cofactor gives `b · K^n = β^n · e · Q'` in `ℂ[y][x₀]`.

With `hyperD_disc_data` this gives the hypersurface data for any `H ⊇ V(e)` of the form `b · K · (base)`, for example a
covering hypersurface containing the conductor element. `x₀` and the base are unchanged.
-/

noncomputable section

open Polynomial UniqueFactorizationMonoid

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ}

/-- **Every nonzero `e ∈ ℂ[x₀, y]` has a separable model in `x₀`** whose zero set, up to a base factor, contains
that of `e`. -/
theorem exists_sep_model (e : MvPolynomial (Fin (m' + 1)) ℂ) (he : e ≠ 0) :
    ∃ (K : MvPolynomial (Fin (m' + 1)) ℂ) (b : MvPolynomial (Fin m') ℂ), b ≠ 0 ∧ lcX K * discX K ≠ 0 ∧
      ∀ z : Fin (m' + 1) → ℂ, MvPolynomial.eval z e = 0 →
        MvPolynomial.eval z (MvPolynomial.rename Fin.succ b * K) = 0 := by
  classical
  set R := MvPolynomial (Fin m') ℂ
  set F := FractionRing R
  set ι := algebraMap R F with hι
  have hιi : Function.Injective ι := IsFractionRing.injective R F
  set P := MvPolynomial.finSuccEquiv ℂ m' e with hP
  have hP0 : P ≠ 0 := fun h => he ((MvPolynomial.finSuccEquiv ℂ m').injective (h.trans (map_zero _).symm))
  have hPF0 : P.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hιi).2 hP0
  set g : F[X] := radical (P.map ι) with hg
  have hgsep : g.Separable := PerfectField.separable_iff_squarefree.2 squarefree_radical
  have hg0 : g ≠ 0 := hgsep.ne_zero
  obtain ⟨n, hn⟩ := exists_dvd_radical_self_pow hPF0
  obtain ⟨Q, hQ⟩ := hn
  -- clear the denominators of `g`
  obtain ⟨β, hβM, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
  set K' : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) g with hK'
  have hβ0 : ι β ≠ 0 := by
    rw [map_ne_zero_iff _ hιi]
    exact nonZeroDivisors.ne_zero hβM
  have hK'F : K'.map ι = C (ι β) * g := by rw [hβ, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hK'sep : (K'.map ι).Separable := by
    rw [hK'F]
    exact hgsep.unit_mul (isUnit_C.2 (Ne.isUnit hβ0))
  have hK'0 : K' ≠ 0 := fun h => hK'sep.ne_zero (by rw [h, Polynomial.map_zero])
  -- the discriminant
  have hdisc : resultant K' (derivative K') ≠ 0 := by
    intro h0
    have h1 : resultant (K'.map ι) (derivative (K'.map ι)) = 0 := by
      rw [derivative_map]
      change resultant (K'.map ι) ((derivative K').map ι) (K'.map ι).natDegree
        ((derivative K').map ι).natDegree = 0
      rw [natDegree_map_eq_of_injective hιi, natDegree_map_eq_of_injective hιi, resultant_map_map]
      change ι (resultant K' (derivative K')) = 0
      rw [h0, map_zero]
    exact resultant_ne_zero _ _ hK'sep h1
  -- clear the denominators of the cofactor
  obtain ⟨β₂, hβ₂M, hβ₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) Q
  set Q' : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) Q
  have hβ₂0 : β₂ ≠ 0 := nonZeroDivisors.ne_zero hβ₂M
  have hid : C β₂ * K' ^ n = C (β ^ n) * P * Q' := by
    apply Polynomial.map_injective ι hιi
    have hQ'F : Q'.map ι = C (ι β₂) * Q := by rw [hβ₂, Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hK'F, hQ'F, mul_pow, map_pow]
    rw [show g ^ n = P.map ι * Q from hQ]
    ring
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m').symm K', β₂, hβ₂0, ?_, fun z hz => ?_⟩
  · change (MvPolynomial.finSuccEquiv ℂ m' ((MvPolynomial.finSuccEquiv ℂ m').symm K')).leadingCoeff *
      resultant (MvPolynomial.finSuccEquiv ℂ m' ((MvPolynomial.finSuccEquiv ℂ m').symm K'))
        (derivative (MvPolynomial.finSuccEquiv ℂ m' ((MvPolynomial.finSuccEquiv ℂ m').symm K'))) ≠ 0
    rw [AlgEquiv.apply_symm_apply]
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hK'0) hdisc
  · -- evaluate the identity at `z = (t, y)`
    let ψ : R[X] →+* ℂ :=
      (Polynomial.evalRingHom (z 0)).comp (Polynomial.mapRingHom (MvPolynomial.eval (Fin.tail z)))
    have hψC : ∀ r : R, ψ (C r) = MvPolynomial.eval (Fin.tail z) r := fun r => by
      change ((C r).map (MvPolynomial.eval (Fin.tail z))).eval (z 0) = _
      rw [Polynomial.map_C, eval_C]
    have hψ : ∀ q : R[X], ψ q = MvPolynomial.eval z ((MvPolynomial.finSuccEquiv ℂ m').symm q) := fun q => by
      change (q.map (MvPolynomial.eval (Fin.tail z))).eval (z 0) = _
      conv_rhs => rw [← Fin.cons_self_tail z, MvPolynomial.eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]
    have hev := congrArg ψ hid
    rw [map_mul, map_pow, map_mul, map_mul, hψC, hψC, hψ P, hP, AlgEquiv.symm_apply_apply, hz, mul_zero,
      zero_mul] at hev
    rw [map_mul, MvPolynomial.eval_rename, ← hψ K']
    change MvPolynomial.eval (Fin.tail z) β₂ * ψ K' = 0
    rcases mul_eq_zero.1 hev with h | h
    · rw [h, zero_mul]
    · by_contra hne
      exact pow_ne_zero n (right_ne_zero_of_mul hne) h

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
