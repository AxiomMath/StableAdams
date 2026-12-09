/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ConstantSheaf.ComplexPointsComparisonPullback
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteEtalePullback
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ShortExactSequence
public import StableAdams.Topology.Sheaves.ConstantSheaf.SingularRestriction

@[expose] public section

attribute [local irreducible] CategoryTheory.Abelian.Ext.instAddCommGroup

/-!
# The transfer of constant-coefficient classes as a pullback

`cTransfer_eq_extPull`: for a continuous map `φ : AffPt B' ⟶ AffPt B` of point spaces of finite-type
`ℂ`-algebras and a class `z` of the constant sheaf `k` over an open `V`, the transfer
`cTransfer k φ V n z` is `extPull φ V` of `z` followed by the constant-sheaf pullback map
`cPull k φ`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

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

section aff

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [CommRing B'] [Algebra ℂ B']
  [Algebra.FiniteType ℂ B'] (φ : TopCat.of (AffPt B') ⟶ TopCat.of (AffPt B))

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [DiscreteTopology G] in
lemma cTransfer_eq_extPull (V : Opens (TopCat.of (AffPt B))) (n : ℕ) (z : Ext.{0} (freeOpen V) (kX k B) n) :
    cTransfer k φ V n z = (extPull φ V _ n z).comp (Ext.mk₀ (cPull k φ)) (add_zero n) := by
  unfold cTransfer
  rw [extPull_apply, Ext.comp_assoc_of_third_deg_zero]

variable (u : TopCat.of (AffPt B) ⟶ ptFunctor.obj W)

end aff

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
