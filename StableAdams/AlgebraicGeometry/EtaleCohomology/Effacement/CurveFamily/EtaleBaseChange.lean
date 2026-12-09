/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteEtaleTrivialization
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.BoundedDimension
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.StalkVectorSpace
public import StableAdams.Topology.Sheaves.Leray.R1ComponentRestriction
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.EtaleBaseHigherVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.FiniteClosedStratum
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.HypersurfaceComplement

@[expose] public section

/-!
# The base map of a curve family on spectra

Let `G' : ℂ[x₀, …, x_m] → A` be a curve family and `P = ℂ[x₁, …, x_m]`.

* `baseSpec G'`: the map `Spec A ⟶ Spec P` given by `G' ∘ rename succ`, a map over `Spec ℂ`
  (`specStr_base`);
* `ptSpecIso`: `Pt(Spec A) ≅ Pt A`, the analytic space of `Spec A` as `AffPt A`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.AlgebraicPermutativeCategories.HigherKilling MvPolynomial AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (δ : MvPolynomial (Fin m) ℂ) {W' : Over SpecC} (u : W' ⟶ specOver (Localization.Away δ))

/-- `Spec A ⟶ Spec P` through `G' ∘ rename succ`. -/
abbrev baseSpec : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin m) ℂ)) :=
  Spec.map (CommRingCat.ofHom ((G'.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) :
    MvPolynomial (Fin m) ℂ →+* A))

lemma specStr_base : specStr A = baseSpec G' ≫ specStr (MvPolynomial (Fin m) ℂ) := by
  simp only [specStr, baseSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]

/-- `Pt(Spec A) ≅ Pt A`. -/
abbrev ptSpecIso : ptFunctor.obj (Over.mk (specStr A)) ≅ TopCat.of (AffPt A) :=
  TopCat.isoOfHomeo (affPtHomeomorph A).symm

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
