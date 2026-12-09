/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.AffineScheme
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The dimension of the coordinate ring of `Spec A`

* `ringKrullDim_ZAlg_specStr`: `dim Γ(Spec A) = dim A`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
 StableAdams.AlgebraicPermutativeCategories
 StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- `dim Γ(Spec A) = dim A`. -/
lemma ringKrullDim_ZAlg_specStr (A : Type) [CommRing A] [Algebra ℂ A] :
    ringKrullDim (ZAlg (Over.mk (specStr A))) = ringKrullDim A :=
  ringKrullDim_eq_of_ringEquiv (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [Algebra (MvPolynomial (Fin m) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) A]
  [Module.Finite (MvPolynomial (Fin m) ℂ) A]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
