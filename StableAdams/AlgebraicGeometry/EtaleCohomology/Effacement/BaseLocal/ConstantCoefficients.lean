/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiniteStalkDegreeZero
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteEtaleTrivialization
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finiteness of `H⁰` of the fibres of a curve family

* `finite_H0_curveSigma_fibre_all`: for a finite `G : ℂ[x₀, …, x_m] → A` and a finite field `k`,
  every fibre of the projection `curveSigma G` has finite `H⁰` with coefficients in `k`
  (`curve_H0_finite_self`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories
 StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling AlgebraicGeometry
 StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}

/-- **The fibres of the retained curve family have finite `H⁰`.** -/
theorem finite_H0_curveSigma_fibre_all (k : Type) [Field k] [Finite k] (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (w : Fin m → ℂ) :
    Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (curveSigma G ⁻¹' ({w} : Set (Fin m → ℂ))))) 0) := by
  have : IsReduced (A ⧸ (fibIdeal G w).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have := curve_H0_finite_self k (fibCurveMap G w) (finite_fibCurveMap G hG w)
  let eI := TopCat.isoOfHomeo (X := TopCat.of (curveSigma G ⁻¹' ({w} : Set (Fin m → ℂ))))
    (Y := TopCat.of (AffPt (A ⧸ (fibIdeal G w).radical))) (fibreHomeo G w)
  exact Finite.of_surjective _ (ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map eI.hom) 0).2

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
