module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.FiniteInjective
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.BirationalExtension
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coverings pass to a finite injective extension off the conductor

**`cover_comp_pt`**: let `G : ℂ[x₁, …, x_m] → A` with `A` of finite type, `φ : A → B` finite and
injective, `d ∈ A` a conductor element (`φ(d) · B ⊆ φ(A)`), and `e` a polynomial such that `d` is
nonzero at every point of `A` where `G e` is nonzero. If the coordinate map of `G` is a covering
over an open set `s ⊆ ℂ^m` on which `e` does not vanish, then so is the coordinate map of `φ ∘ G`.
-/

noncomputable section

open CategoryTheory MvPolynomial Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {m : ℕ}

/-- **Covering transport through a finite birational map, with a pointwise conductor polynomial.** -/
theorem cover_comp_pt [Algebra.FiniteType ℂ A] (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A)
    (φ : A →ₐ[ℂ] B) (hφ : Function.Injective φ) (hφf : (φ : A →+* B).Finite) {d : A}
    (hcond : ∀ b, ∃ a, φ a = φ d * b) {e : MvPolynomial (Fin m) ℂ} (hde : ∀ y : AffPt A, y (G e) ≠ 0 → y d ≠ 0)
    {s : Set (Fin m → ℂ)} (hs : IsOpen s) (hse : ∀ z ∈ s, MvPolynomial.eval z e ≠ 0)
    (hcov : IsCoveringMapOn (coordMap G) s) : IsCoveringMapOn (coordMap (φ.comp G)) s := by
  have hBft : Algebra.FiniteType ℂ B := by
    let _ : Algebra A B := (φ : A →+* B).toAlgebra
    have : Module.Finite A B := hφf
    have : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
    exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hfac : coordMap (φ.comp G) = coordMap G ∘ comap φ := by funext x i; rfl
  have hdx : ∀ x : AffPt B, MvPolynomial.eval (coordMap (φ.comp G) x) e ≠ 0 → x (φ d) ≠ 0 := by
    intro x hx
    exact hde (comap φ x) (by rwa [← apply_q_eq_eval] at hx)
  have hcm := hcov.isCoveringMap_restrictPreimage
  let h : (coordMap (φ.comp G)) ⁻¹' s → (coordMap G) ⁻¹' s := fun x =>
    ⟨comap φ x.1, by rw [Set.mem_preimage, ← Function.comp_apply (f := coordMap G), ← hfac]; exact x.2⟩
  have hinj : Function.Injective h := by
    intro x x' hxx'
    exact Subtype.ext (comap_injOn_conductor φ hcond (congrArg Subtype.val hxx') (hdx x.1 (hse _ x.2)))
  have hsurj : Function.Surjective h := by
    intro y
    obtain ⟨x, hx⟩ := comap_surjective φ hφ hφf.to_isIntegral y.1
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    rw [Set.mem_preimage, hfac, Function.comp_apply, hx]; exact y.2
  have hcont : Continuous h := ((continuous_comap φ).comp continuous_subtype_val).subtype_mk _
  have hcl : IsClosedMap h := (isClosedMap_comap φ hφf).restrictPreimage ((coordMap G) ⁻¹' s)
  let hh := (Equiv.ofBijective h ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hcl
  have hcomp : s.restrictPreimage (coordMap (φ.comp G)) = s.restrictPreimage (coordMap G) ∘ hh := by
    funext x; rfl
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage (f := coordMap (φ.comp G)) (s := s) hs
    (hs.preimage continuous_coordMap) ?_
  rw [hcomp]
  exact hcm.comp_homeomorph hh

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
