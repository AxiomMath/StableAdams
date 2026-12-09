/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Quotient
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiniteStalkDegreeOne
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibres of a finite curve family have finite `H¹`

Let `G : ℂ[x₀, …, x_m] → A` be a curve family with projection `σ = curveSigma G : AffPt A → ℂ^m`.

* `curveSigma_preimage_eq`: the fibre `σ⁻¹{w}` is the zero set of `fibIdeal G w = (G x_{i+1} - wᵢ)`;
* `fibreHomeo`: `σ⁻¹{w} ≃ₜ AffPt(A ⧸ √(fibIdeal G w))`;
* **`finite_H1_curveSigma_fibre_all`**: for `G` finite and `k` a finite field, every fibre has
  finite `H¹(-; k)`. This is `curve_H1_finite_self`: the reduced fibre curve is finite over `ℂ[x₀]`
  (`finite_fibCurveMap`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories
 StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.ArithmeticFractureSquare.Serre MvPolynomial AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}

/-- The fibre of the curve family is the zero set of `fibIdeal`. -/
lemma curveSigma_preimage_eq (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (w : Fin m → ℂ) :
    curveSigma G ⁻¹' ({w} : Set (Fin m → ℂ)) = zeroSet (fibIdeal G w) := by
  ext x
  constructor
  · intro hx a ha
    have hx' : ∀ i, x (G (X i.succ)) = w i := fun i => congrFun hx i
    have hle : fibIdeal G w ≤ RingHom.ker (x : A →+* ℂ) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      change x (G (X i.succ) - algebraMap ℂ A (w i)) = 0
      rw [map_sub, AlgHom.commutes, hx' i]
      simp
    exact hle ha
  · intro hx
    funext i
    have h := hx _ (Ideal.subset_span ⟨i, rfl⟩)
    change x (G (X i.succ) - algebraMap ℂ A (w i)) = 0 at h
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
    exact h

/-- `σ⁻¹{w} ≃ₜ Pt(A ⧸ √(fibIdeal G w))`. -/
def fibreHomeo (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (w : Fin m → ℂ) :
    (curveSigma G ⁻¹' ({w} : Set (Fin m → ℂ))) ≃ₜ AffPt (A ⧸ (fibIdeal G w).radical) :=
  ((Homeomorph.setCongr (curveSigma_preimage_eq G w)).trans
    (Homeomorph.setCongr (zeroSet_radical (fibIdeal G w)))).trans (quotPtHomeo (fibIdeal G w).radical).symm

/-- **The fibres of the retained curve family have finite `H¹`.** -/
theorem finite_H1_curveSigma_fibre_all (k : Type) [Field k] [Finite k] (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (w : Fin m → ℂ) :
    Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (curveSigma G ⁻¹' ({w} : Set (Fin m → ℂ))))) 1) := by
  have : IsReduced (A ⧸ (fibIdeal G w).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have hfin := curve_H1_finite_self k (fibCurveMap G w) (finite_fibCurveMap G hG w)
  let eI := TopCat.isoOfHomeo (X := TopCat.of (curveSigma G ⁻¹' ({w} : Set (Fin m → ℂ))))
    (Y := TopCat.of (AffPt (A ⧸ (fibIdeal G w).radical))) (fibreHomeo G w)
  let L := LinearEquiv.ofBijective (ConstCoh.Hmap k (TopCat.toSSet.map eI.hom) (0 + 1))
    (ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map eI.hom) (0 + 1))
  have : Module.Finite k (ConstCoh.H k (TopCat.toSSet.obj
      (TopCat.of (curveSigma G ⁻¹' ({w} : Set (Fin m → ℂ))))) (0 + 1)) := Module.Finite.equiv L
  exact Module.finite_of_finite k

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
