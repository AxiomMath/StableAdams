/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.SerreFibration
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocalSystem
public import StableAdams.Topology.Covering.PuncturedPlane.ContractibleBasis
public import Mathlib.RingTheory.Finiteness.Cardinality
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochain

@[expose] public section

/-!
# The full projection of a curve family in coordinates

`fullProj_val_eq`: for a curve family `G` and a subset `O` of the base, the full projection
`fullProj G O` of the points `fibX G O` over `O` is given by `curveSigma G` on the underlying
points.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling Simplicial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (J : Ideal A)
  {m : ℕ} (π : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ)) {D : Set (Fin m → ℂ)}
  (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
  {D' : Set (Fin m → ℂ)}
  (hSZ : IsSerreFibration (⟨D'.restrictPreimage (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π),
    (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π).hom.continuous.restrictPreimage⟩ :
      C((comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π) ⁻¹' D', D')))

variable (O : Opens (TopCat.of (Fin m → ℂ))) (hOD : (O : Set (Fin m → ℂ)) ⊆ D) (hOD' : (O : Set (Fin m → ℂ)) ⊆ D')

section curve

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

lemma fullProj_val_eq (O : Set (Fin m → ℂ)) (x : fibX G O) : ((fullProj G O) x).1 = curveSigma G x.1 := rfl

variable (k : Type) [Field k] [Finite k] [Algebra.FiniteType ℂ A] (J : Ideal A)

end curve

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
