/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.AffineScheme
public import StableAdams.Topology.Sheaves.Cohomology.Pullback
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.SingularComponent
public import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph

@[expose] public section

/-!
# Point spaces of affine schemes and the conjugate of a map of points

* `extPull_eq_zero_congr`: vanishing of a pulled-back class transfers along an equality of maps;
* `ptAffTopIso W`: for `W` affine over `Spec ℂ`, the homeomorphism
  `ptAffHomeo W : Pt(W) ≃ₜ AffPt(Γ W)` as an isomorphism of spaces;
* `affConj`: for `g' : W' ⟶ W` with `W` and `W'` affine, the conjugate `AffPt(Γ W') ⟶ AffPt(Γ W)` of
  `Pt(g')` by these isomorphisms.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- Vanishing of a pullback only depends on the map. -/
lemma extPull_eq_zero_congr {X Y : TopCat.{0}} {a b : X ⟶ Y} (hab : a = b) (U : Opens Y) (F : OSh Y) (n : ℕ)
    (x : Ext.{0} (freeOpen U) F n) (h : extPull a U F n x = 0) : extPull b U F n x = 0 := by
  subst hab
  exact h

/-- `Pt(W) ≅ AffPt(Γ W)` as an isomorphism of spaces. -/
abbrev ptAffTopIso (W : Over SpecC) [IsAffine W.left] : ptFunctor.obj W ≅ TopCat.of (AffPt (ZAlg W)) :=
  TopCat.isoOfHomeo (ptAffHomeo W)

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ)
  (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (J : Ideal A) (π : TopCat.of (AffPt A) ⟶ TopCat.of (Fin m → ℂ)) {D : Set (Fin m → ℂ)}
  (hS : IsSerreFibration (⟨D.restrictPreimage π, π.hom.continuous.restrictPreimage⟩ : C(π ⁻¹' D, D)))
  (hSZ : IsSerreFibration (⟨D.restrictPreimage (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π),
    (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π).hom.continuous.restrictPreimage⟩ :
      C((comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ π) ⁻¹' D, D)))
  (hOD : (complOpen δ : Set (Fin m → ℂ)) ⊆ D)
  (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [DiscreteTopology G]
  (W : Over SpecC) (g : W ⟶ specOver (Localization.Away δ)) (e : ptFunctor.obj W ≃ₜ (isoFrames (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))) (complOpen δ) (contrOpens (complOpen δ)) (fun _ hU => ⟨hU.1, hU.2.1⟩) (contrOpens_basis (complOpen δ)) (fun U => Ext.{0} (freeOpen ((Opens.map π).obj U)) (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) 1) (fun U => genClassToR π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) U)
      (fun h c => extRes ((Opens.map π).monotone h) c) (fun _ _ h c => genClassToR_natural π _ h c)
      (fun U hU y hy => germ_genClassToR_bijective k J π hS hSZ (complOpen δ) hOD U hU y hy) (fun _ a b => map_add _ a b) G).Tot)
  (he : ∀ w, (isoFrames (genR.{0} π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)))) (complOpen δ) (contrOpens (complOpen δ)) (fun _ hU => ⟨hU.1, hU.2.1⟩) (contrOpens_basis (complOpen δ)) (fun U => Ext.{0} (freeOpen ((Opens.map π).obj U)) (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) 1) (fun U => genClassToR π (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) U)
      (fun h c => extRes ((Opens.map π).monotone h) c) (fun _ _ h c => genClassToR_natural π _ h c)
      (fun U hU y hy => germ_genClassToR_bijective k J π hS hSZ (complOpen δ) hOD U hU y hy) (fun _ a b => map_add _ a b) G).proj (e w) = ptAwayHomeo δ (ptFunctor.map g w))
  (r : ℕ) (eG : G ≃+ (Fin r → k))
  [IsAffine W.left] [Algebra.FiniteType ℂ (ZAlg W)] {W' : Over SpecC} [IsAffine W'.left]
  [Algebra.FiniteType ℂ (ZAlg W')] (g' : W' ⟶ W)

/-- The `AffPt`-conjugate of `Pt(g')`. -/
abbrev affConj : TopCat.of (AffPt (ZAlg W')) ⟶ TopCat.of (AffPt (ZAlg W)) :=
  (ptAffTopIso W').inv ≫ ptFunctor.map g' ≫ (ptAffTopIso W).hom

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
