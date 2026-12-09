/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.HypersurfaceComplement
public import Mathlib.Topology.Covering.Basic
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Lemma
public import Mathlib.Topology.Algebra.MvPolynomial
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.HypersurfaceComplement
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.Affine
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteStalk

@[expose] public section

/-!
# Algebraization of finite coverings of a hypersurface complement

Let `δ` be in `ℂ[x₁, …, x_m]` and `O = {δ ≠ 0}` (`complOpen δ`). `O` is preconnected
(`isPreconnected_compl_zero`), nonempty for `δ ≠ 0`, and `Pt(Spec ℂ[x]_δ) ≃ₜ O` (`ptAwayHomeo`, from
`affPtHomeomorph` and `awayPolyH`).

**`exists_alg_of_covering`**: by the affine Riemann existence theorem
(`RDom.riemannExistenceAffine`), every surjective covering map `p : E → O` with finite fibres is the
analytification of a **finite étale surjection** `g : W ⟶ Spec ℂ[x]_δ`: there is a homeomorphism
`Pt(W) ≃ₜ E` over `ptAwayHomeo`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ)

/-- The hypersurface complement `{δ ≠ 0}` as an open of `ℂ^m`. -/
def complOpen : Opens (TopCat.of (Fin m → ℂ)) :=
  ⟨{z | MvPolynomial.eval z δ ≠ 0}, isOpen_ne_fun (MvPolynomial.continuous_eval δ) continuous_const⟩

/-- `Pt(Spec ℂ[x]_δ) ≃ₜ {δ ≠ 0}`. -/
def ptAwayHomeo : ptFunctor.obj (specOver (Localization.Away δ)) ≃ₜ complOpen δ :=
  (affPtHomeomorph (Localization.Away δ)).symm.trans (awayPolyH δ)

lemma complOpen_nonempty (hδ : δ ≠ 0) : Nonempty (complOpen δ) := by
  by_contra h
  apply hδ
  apply MvPolynomial.funext
  intro z
  by_contra hz
  exact h ⟨⟨z, fun h0 => hz (by rw [h0, map_zero])⟩⟩

instance preconnectedSpace_complOpen (δ : MvPolynomial (Fin m) ℂ) : PreconnectedSpace (complOpen δ) :=
  Subtype.preconnectedSpace (isPreconnected_compl_zero δ)

lemma locallyOfFiniteType_away : LocallyOfFiniteType (specOver (Localization.Away δ)).hom := by
  change LocallyOfFiniteType (specStr (Localization.Away δ))
  have : Algebra.FiniteType ℂ (Localization.Away δ) :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance
  exact HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 this)

/-- **Algebraization of finite coverings of a hypersurface complement** (affine Riemann existence). -/
theorem exists_alg_of_covering {E : Type} [TopologicalSpace E] (p : E → complOpen δ) (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (hfin : ∀ v, (p ⁻¹' {v}).Finite) :
    ∃ (W : Over SpecC) (g : W ⟶ specOver (Localization.Away δ)),
      AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      ∃ e : ptFunctor.obj W ≃ₜ E, ∀ w, p (e w) = ptAwayHomeo δ (ptFunctor.map g w) := by
  have := locallyOfFiniteType_away δ
  have : IsAffine (specOver (Localization.Away δ)).left := by change IsAffine (Spec _); infer_instance
  let f : TopCat.of E ⟶ ptFunctor.obj (specOver (Localization.Away δ)) :=
    TopCat.ofHom ⟨(ptAwayHomeo δ).symm ∘ p, (ptAwayHomeo δ).symm.continuous.comp hp.continuous⟩
  have hf : IsCoveringMap f := hp.homeomorph_comp (ptAwayHomeo δ).symm
  have hfs : Function.Surjective f := (ptAwayHomeo δ).symm.surjective.comp hsurj
  have hff : ∀ z, (f ⁻¹' {z}).Finite := fun z => by
    have : f ⁻¹' {z} = p ⁻¹' {ptAwayHomeo δ z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      change (ptAwayHomeo δ).symm (p x) = z ↔ p x = ptAwayHomeo δ z
      exact (ptAwayHomeo δ).symm_apply_eq
    rw [this]
    exact hfin _
  obtain ⟨W, g, h1, h2, h3, e, he⟩ := RDom.riemannExistenceAffine (specOver (Localization.Away δ)) (TopCat.of E) f
    hf hfs hff
  refine ⟨W, g, h1, h2, h3, e, fun w => ?_⟩
  have := he w
  change (ptAwayHomeo δ).symm (p (e w)) = _ at this
  rw [← this, Homeomorph.apply_symm_apply]

variable (k : Type) [Field k] [Finite k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (J : Ideal A) (π : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ)) {D : Set (Fin m → ℂ)}
  (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
  (hSZ : IsSerreFibration (⟨D.restrictPreimage (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π),
    (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π).hom.continuous.restrictPreimage⟩ :
      C((comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π) ⁻¹' D, D)))
  (hOD : (complOpen δ : Set (Fin m → ℂ)) ⊆ D)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
