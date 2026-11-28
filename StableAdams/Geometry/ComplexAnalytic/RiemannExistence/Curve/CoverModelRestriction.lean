module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.AnalyticProperties
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The part of a covering of a normal curve over `Z°`

`πR A R : AffPt R → AffPt A` is the map of points induced by `A → R`. For a map
`fA : E → AffPt A`, `Eo S fA = fA⁻¹(Z°)` is the part of `E` over `Z° = Zo S A`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]
  [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R] [Algebra (AS S) R]
  [IsScalarTower ℂ (AS S) R] [Algebra ℂ[X] R] [IsScalarTower ℂ[X] A R] [IsScalarTower ℂ[X] (AS S) R]
  [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R]

/-- `πR : AffPt R → AffPt A`. -/
abbrev πR (A R : Type) [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [Algebra A R]
    [IsScalarTower ℂ A R] : AffPt R → AffPt A := AffPt.comap (IsScalarTower.toAlgHom ℂ A R)

variable (hπ : IsOpenEmbedding (πR A R)) (hrπ : range (πR A R) = Zo S A)
  {E : Type} [TopologicalSpace E] {fA : E → AffPt A}

variable (S fA) in
/-- `E° = fA⁻¹(Z°)`. -/
abbrev Eo : Set E := fA ⁻¹' Zo S A

variable [T2Space E] (hcov : IsCoveringMap fA) (hfin : ∀ z, (fA ⁻¹' {z}).Finite)

end Artin

end StableAdams.EtaleHomotopyType
