/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Basic
import Mathlib.RingTheory.TotallySplit
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The base-point form of `EtKill`

**`etKill_base`**: `EtKill F n` applied to the neighbourhood `ℂ[x]` itself: every class of `F` on
`ℂ^m` dies along `etPt : AffPt R'' ⟶ ℂ^m` for an étale `ℂ[x] → R''` with a prime over any given
prime.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

set_option maxHeartbeats 1000000 in
/-- **Base-point form of `EtKill`**: every class on `ℂ^m` itself dies along the point map of an étale `ℂ[x] → R''`
with a prime over any given prime of `ℂ[x]`. -/
theorem etKill_base {m : ℕ} {F : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} (h : EtKill F n)
    (z : Ext.{0} (topFree (TopCat.of (Fin m → ℂ))) F n) (𝔭 : Ideal (MvPolynomial (Fin m) ℂ)) [𝔭.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra (MvPolynomial (Fin m) ℂ) R'')
      (_ : Algebra.Etale (MvPolynomial (Fin m) ℂ) R'') (Q : Ideal R'') (_ : Q.IsPrime),
      Q.comap (algebraMap (MvPolynomial (Fin m) ℂ) R'') = 𝔭 ∧
      (letI : Algebra ℂ R'' :=
        ((algebraMap (MvPolynomial (Fin m) ℂ) R'').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
      haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      pullTop (etPt (m := m) (R' := R'')) z = 0) := by
  have h0 := h (MvPolynomial (Fin m) ℂ)
  obtain ⟨R'', i1, i2, i3, Q, hQ, hQc, hk⟩ := h0 (pullTop _ z) 𝔭
  refine ⟨R'', i1, i2, i3, Q, hQ, hQc, ?_⟩
  rw [pullTop_comp_eq_zero_iff] at hk
  let _ : Algebra ℂ R'' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R'').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have hmor : ∀ g g' : TopCat.of (AffPt R'') ⟶ TopCat.of (Fin m → ℂ), g = g' → pullTop g z = 0 → pullTop g' z = 0 :=
    fun g g' e hz => e ▸ hz
  refine hmor _ _ ?_ hk
  ext χ i
  rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
