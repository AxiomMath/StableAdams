/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.IdealStratum.Basic
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.BadLocusTopology
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.HypersurfaceGerm
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Serre loci of ideal strata through a covering projection

For an ideal stratum `V(I)` of a curve family, take a continuous `ν : V(I) → ℂ^d` and an open `O`:
* `idealProjComp`: the composite `ν ∘ ρ : ρ⁻¹(ν⁻¹ O) → O`;
* **`idealRho_serre_of_proj`**: if `ν` is a covering over `O` and `ν ∘ ρ` is a Serre fibration over `O`, then `ρ` is a
  Serre fibration over `ν⁻¹ O` (`isSerreFibration_of_comp_covering`, Mathlib
  `isCoveringMap_restrictPreimage`);
* **`idealStratPushStalk_bijective_of_proj`**: the degree-zero comparison `σ_* k ⟶ i_*(ρ_* k)` over `V(I)` is
  stalkwise bijective at every `z` with `ν z ∈ O`. Contractible sheets come from `exists_contractible_nbhd`.

For the strata of the recursion, `ν` is the Noether-normalizing finite projection of `V(I)` and `ν ∘ ρ` is a finite
curve family over `ℂ^d`, Serre over a dense open by `serre_nonNP`.
-/
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (I : Ideal (MvPolynomial (Fin m) ℂ)) {d : ℕ} (ν : idealW I → (Fin d → ℂ)) (hνc : Continuous ν)
  {O : Set (Fin d → ℂ)}

/-- The composite `ν ∘ ρ` over `O`. -/
def idealProjComp : C(idealRho G' I ⁻¹' (ν ⁻¹' O), O) :=
  ⟨fun x => ⟨ν (idealRho G' I x.1), x.2⟩,
    ((hνc.comp ((idealRho G' I).hom.continuous.comp continuous_subtype_val))).subtype_mk _⟩

/-- **`ρ` is a Serre fibration over `ν⁻¹ O`** when `ν ∘ ρ` is one over `O` and `ν` is a covering over `O`. -/
theorem idealRho_serre_of_proj (hcovO : IsCoveringMapOn ν O)
    (hS : IsSerreFibration (idealProjComp G' I ν hνc (O := O))) :
    IsSerreFibration (⟨(ν ⁻¹' O).restrictPreimage (idealRho G' I),
      (idealRho G' I).hom.continuous.restrictPreimage⟩ : C(idealRho G' I ⁻¹' (ν ⁻¹' O), ν ⁻¹' O)) := by
  let ν' : C(ν ⁻¹' O, O) := ⟨O.restrictPreimage ν, hνc.restrictPreimage⟩
  have hν' : IsCoveringMap ν' := hcovO.isCoveringMap_restrictPreimage
  exact isSerreFibration_of_comp_covering _ ν' hν' hS

variable [Algebra.FiniteType ℂ A]

/-- **The degree-zero comparison over `V(I)` is stalkwise bijective over the covering locus of a projection.** Let
`ν : V(I) → ℂ^d` be a covering over the open `O`, with `ν ∘ ρ` a Serre fibration over `O`. Then the stalk map of
`σ_* k ⟶ i_*(ρ_* k)` is bijective at every `z ∈ V(I)` with `ν z ∈ O`. -/
theorem idealStratPushStalk_bijective_of_proj (k : Type) [Field k]
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hO : IsOpen O) (hcovO : IsCoveringMapOn ν O) (hS : IsSerreFibration (idealProjComp G' I ν hνc (O := O)))
    (z : idealW I) (hz : ν z ∈ O) :
    Function.Bijective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I)) z)).map
        (gStratPushHom k (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) (idealRho G' I)
          (idealRho_sq G' I)).hom ≫
          TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))
          ((oPush (idealRho G' I)).obj (kX k (A ⧸ idealJ G' I))).obj z)) := by
  refine idealStratPushStalk_bijective G' I k hG' hH hcov (idealRho_serre_of_proj G' I ν hνc hcovO hS) z ?_
  intro W' hzW'
  obtain ⟨V, hV, hzV, hVW, hVO, hc⟩ := exists_contractible_nbhd hνc hcovO hO hz W'.isOpen hzW'
  exact ⟨⟨V, hV⟩, hzV, hVW, hVO, hc⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
