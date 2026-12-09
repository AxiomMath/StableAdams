/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.FiniteEtaleTrivialization
public import StableAdams.Tactic.Extensions
public import StableAdams.Topology.Sheaves.LocalSystem.FrameLiftTrivialization
public import StableAdams.Topology.Sheaves.Cohomology.PullbackComp

@[expose] public section

/-!
# The points of `Spec ℂ[x]_δ` as a map to `{δ ≠ 0}`

`ptAwayHom δ` is the homeomorphism `ptAwayHomeo δ : Pt(Spec ℂ[x]_δ) ≃ₜ {δ ≠ 0}` as a morphism of
spaces `Pt(Spec ℂ[x]_δ) ⟶ {δ ≠ 0}`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ)

/-- `ptAwayHomeo` as a map of spaces `Pt(Spec ℂ[x]_δ) ⟶ {δ ≠ 0}`. -/
def ptAwayHom : ptFunctor.obj (specOver (Localization.Away δ)) ⟶ TopCat.of (complOpen δ) :=
  TopCat.ofHom ⟨ptAwayHomeo δ, (ptAwayHomeo δ).continuous⟩

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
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

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
