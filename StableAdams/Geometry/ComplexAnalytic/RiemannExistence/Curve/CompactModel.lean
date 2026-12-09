module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModelPoints
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOfFiniteEtale
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModelPointsSurjective
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.IntegralClosure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic space of a normal curve is the compact model over `ℂ`

In the normal-curve setting (`A` an integrally closed domain finite over `ℂ[t]`, `R = A[1/g]`
finite étale over `AS S`):

* `affPtHomeoOfEquiv e : AffPt B ≃ₜ AffPt A` for an algebra isomorphism `e : A ≃ₐ[ℂ] B`;
* **`exists_curve_compactModel`**: the covering `pR : AffPt R → ℂ ∖ S` has a compact model `X` with
  `q⁻¹(ℂ) ≃ₜ AffPt A = Z(ℂ)`, compatible with the coordinate `t` and sending `ι y` to the restriction of
  `y` to `A`.

So `Z(ℂ)` is the part over `ℂ` of a compact Riemann surface with a holomorphic coordinate, and it is
unibranch at the points over `S`. This is the analytic structure of normal curves needed for
branch-point extension.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- Points are functorial for algebra isomorphisms. -/
def affPtHomeoOfEquiv {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) : AffPt B ≃ₜ AffPt A where
  toFun := AffPt.comap e.toAlgHom
  invFun := AffPt.comap e.symm.toAlgHom
  left_inv χ := AlgHom.ext fun b => by simp
  right_inv ψ := AlgHom.ext fun a => by simp
  continuous_toFun := AffPt.continuous_comap _
  continuous_invFun := AffPt.continuous_comap _

lemma affPtHomeoOfEquiv_apply {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (χ : AffPt B) (a : A) : affPtHomeoOfEquiv e χ a = χ (e a) := rfl

variable {S : Finset ℂ} {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A] [IsIntegrallyClosed A]
  [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R] [Algebra (AS S) R]
  [IsScalarTower ℂ (AS S) R] [Algebra ℂ[X] R] [IsScalarTower ℂ[X] A R] [IsScalarTower ℂ[X] (AS S) R]
  [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R]

set_option synthInstance.maxHeartbeats 200000 in
/-- **The analytic space of a normal curve.** -/
theorem exists_curve_compactModel (hinj : Function.Injective (algebraMap ℂ[X] A)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X), T2Space X ∧ CompactSpace X ∧
      IsManifold 𝓘(ℂ) ω X ∧ ∃ (q : X → RS) (ι : AffPt R → X), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q ∧
        IsProperMap q ∧ (∀ y, (q ⁻¹' {y}).Finite) ∧ IsOpenEmbedding ι ∧ Dense (range ι) ∧
        range ι = q ⁻¹' (BS S)ᶜ ∧ (∀ y, q (ι y) = (((pR S R y : ℂ)) : RS)) ∧
        ∃ Ψ : Ωq q ≃ₜ AffPt A, (∀ x, Ψ x (algebraMap ℂ[X] A Polynomial.X) = chart0 (q x)) ∧
          ∀ (x : Ωq q) (y : AffPt R), x.1 = ι y →
            Ψ x = AffPt.comap (IsScalarTower.toAlgHom ℂ A R) y := by
  obtain ⟨X, tX, cX, hT2, hcpt, hman, q, ι, hq, hprop, hfib, hι, hdense, hrange, hqι, Φ, hΦt, hΦι⟩ :=
    exists_compactModel_pts S (isCoveringMap_pR S R) (finite_pR S R)
  let e : A ≃ₐ[ℂ] Cint S (pR S R) := AlgEquiv.ofBijective (θA S R) (bijective_θA hinj)
  refine ⟨X, tX, cX, hT2, hcpt, hman, q, ι, hq, hprop, hfib, hι, hdense, hrange, hqι,
    Φ.trans (affPtHomeoOfEquiv e), fun x => ?_, fun x y hxy => ?_⟩
  · change Φ x (θA S R (algebraMap ℂ[X] A Polynomial.X)) = _
    have : θA S R (algebraMap ℂ[X] A Polynomial.X) = coordC S (pR S R) := by
      apply Subtype.ext; apply Subtype.ext
      funext z
      rw [θA_apply, coordC_apply, ← IsScalarTower.algebraMap_apply, eval_algebraMap_poly (S := S),
        Polynomial.eval_X]
    rw [this, hΦt]
  · refine AlgHom.ext fun a => ?_
    change Φ x (θA S R a) = y (algebraMap A R a)
    rw [hΦι x y hxy, θA_apply]

end Artin

end StableAdams.EtaleHomotopyType
