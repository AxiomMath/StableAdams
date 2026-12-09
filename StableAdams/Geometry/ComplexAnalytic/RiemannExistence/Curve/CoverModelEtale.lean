module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.AnalyticProperties
public import Mathlib.Tactic.Lemma
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.CoverModel

@[expose] public section

/-!
# Evaluating polynomials at points of a normal curve

`eval_algebraMap_A`: a point `χ` of `AffPt A` sends the image in `A` of a polynomial
`f ∈ ℂ[t]` to `f` evaluated at the coordinate `tA A χ`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A] [IsIntegrallyClosed A]
  [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R] [Algebra (AS S) R]
  [IsScalarTower ℂ (AS S) R] [Algebra ℂ[X] R] [IsScalarTower ℂ[X] A R] [IsScalarTower ℂ[X] (AS S) R]
  [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R]

omit [IsDomain A] [Module.Finite ℂ[X] A] [IsIntegrallyClosed A] [Module.Finite (AS S) R]
  [Algebra.Etale (AS S) R] [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R] in
/-- Points of `A` evaluate polynomials through the coordinate. -/
lemma eval_algebraMap_A (χ : AffPt A) (f : ℂ[X]) : χ (algebraMap ℂ[X] A f) = f.eval (tA A χ) := by
  have h0 : χ.comp (IsScalarTower.toAlgHom ℂ ℂ[X] A) = aeval (tA A χ) :=
    Polynomial.algHom_ext (by simp [tA])
  have := congrArg (fun φ : ℂ[X] →ₐ[ℂ] ℂ => φ f) h0
  simpa [Polynomial.coe_aeval_eq_eval] using this

variable (hπ : IsOpenEmbedding (πR A R)) (hrπ : range (πR A R) = Zo S A)
  {E : Type} [TopologicalSpace E] {fA : E → AffPt A} (hcont : Continuous fA)

variable [T2Space E] (hcov : IsCoveringMap fA) (hfin : ∀ z, (fA ⁻¹' {z}).Finite)
  (htprop : IsProperMap (tA A)) (htfin : ∀ t : ℂ, (tA A ⁻¹' {t}).Finite)

end Artin

end StableAdams.EtaleHomotopyType
