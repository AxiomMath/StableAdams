/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.DimensionInduction
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.NoetherNormalization
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.SingularPoints
public import StableAdams.RingTheory.KrullDimension.Integral
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `HigherKill` from the dimension induction hypothesis

`IHk p (m + 1)` is `HigherKill p` for every reduced algebra finite over some `P_e = ℂ[x₁, …, x_e]` with
`e ≤ m`.

* **`higherKill_of_ringKrullDim_le`**: an affine `Z` of finite type over `ℂ` with `dim Γ(Z) ≤ m` satisfies
  `HigherKill p`. Noether normalization of `Γ(Z)_red` gives a finite injective `P_s → Γ(Z)_red`, and `s ≤ m` because
  dimension does not drop along an injective integral map. Then `target_of_hk` passes from `Γ(Z)_red`
  back to `Z`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories
 StableAdams.AlgebraicPermutativeCategories.HigherKilling AlgebraicGeometry
 StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {p : ℕ} [Fact p.Prime]

/-- **`HigherKill` on an affine finite-type `Z` of dimension `≤ m`, from `IHk p (m + 1)`.** -/
theorem higherKill_of_ringKrullDim_le {m : ℕ} (hIH : IHk p (m + 1)) (Z : Over SpecC) [IsAffine Z.left]
    [LocallyOfFiniteType Z.hom] (hdim : ringKrullDim (ZAlg Z) ≤ m) : HigherKill p Z := by
  have hft := affCoef_finiteType Z
  have : IsReduced (ZRed Z) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have : Algebra.FiniteType ℂ (ZRed Z) := by
    change ((affCoef Z ≫ mkN Γ(Z.left, ⊤)).hom).FiniteType
    exact RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hft
  have hZ : HigherKill p (Over.mk (specStr (ZRed Z))) := by
    by_cases hN : Nontrivial (ZRed Z)
    · obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ (ZRed Z)
      have hs : s < m + 1 := by
        let _ : Algebra (MvPolynomial (Fin s) ℂ) (ZRed Z) := (g : MvPolynomial (Fin s) ℂ →+* ZRed Z).toAlgebra
        have : Module.Finite (MvPolynomial (Fin s) ℂ) (ZRed Z) := hfin
        have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (ZRed Z) := inferInstance
        have h1 := ringKrullDim_le_of_injective (R := MvPolynomial (Fin s) ℂ) (S := ZRed Z) hinj
        rw [ringKrullDim_mvPolynomial_fin] at h1
        have h2 : ringKrullDim (ZRed Z) ≤ ringKrullDim (ZAlg Z) :=
          ringKrullDim_quotient_le (nilradical Γ(Z.left, ⊤))
        have h3 : (s : WithBot ℕ∞) ≤ m := h1.trans (h2.trans hdim)
        have h4 : s ≤ m := by exact_mod_cast h3
        omega
      exact hIH s hs (ZRed Z) g hfin
    · rw [not_nontrivial_iff_subsingleton] at hN
      let g : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] ZRed Z := MvPolynomial.aeval Fin.elim0
      exact hIH 0 (Nat.succ_pos m) (ZRed Z) g
        (RingHom.Finite.of_surjective _ fun b => ⟨0, Subsingleton.elim _ _⟩)
  intro q c
  exact target_of_hk p Z hZ q c

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
