/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.IdealStratum.SerreLocus
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.HypersurfaceGerm
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.GermBijective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The adjoint general stratum comparison and germ bijectivity of `i^*(σ_* k)` on sheets

* **`gStratPullHom`**: the adjoint `i^*(σ_* k) ⟶ ρ_* k` of `gStratPushHom`, with `gStratPullHom_adj`.
* `gStratPushStalk_comp`, **`gStratPullStalk_bijective_iff`**: on stalks, the comparison followed by
  `stalkPushforward` is `uStalkTop` followed by the stalk of the adjoint. Since `uStalkTop` is an isomorphism
  (`isIso_uStalkTop`), the two are bijective together. Here the stratum `W` is an
  arbitrary subset of the base.
* **`idealPull_germ_bijective_on`**: for an ideal stratum `V(I)` of a curve family and a projection
  `ν : V(I) → ℂ^d` that is a covering over `O`, with `ν ∘ ρ` Serre over `O`, the actual sheaf `i_I^*(σ_* k)` has
  bijective germ maps on every contractible open `V ⊆ ν⁻¹ O`. The ingredients are `idealStratPushStalk_bijective_of_proj`, `germ_bijective_of_stalk_bijective` and `push_germ_bijective'`.
-/
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A C : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing C] [Algebra ℂ C] [Algebra.FiniteType ℂ C] {Y : TopCat.{0}} (σ : TopCat.of (AffPt A) ⟶ Y)
  (W : Set Y) (q : A →ₐ[ℂ] C) (ρ : TopCat.of (AffPt C) ⟶ TopCat.of W)
  (hsq : ρ ≫ zIncl (Bs := Y) W = ptHom q ≫ σ)

/-- **The adjoint general comparison** `i^*(σ_* k) ⟶ ρ_* k`. -/
def gStratPullHom :
    (oPull (zIncl (Bs := Y) W)).obj ((oPush σ).obj (kX k A)) ⟶ (oPush ρ).obj (kX k C) :=
  ((oAdj (zIncl (Bs := Y) W)).homEquiv _ _).symm (gStratPushHom k σ W q ρ hsq)

lemma gStratPullHom_adj :
    (oAdj (zIncl (Bs := Y) W)).unit.app ((oPush σ).obj (kX k A)) ≫
      (oPush (zIncl (Bs := Y) W)).map (gStratPullHom k σ W q ρ hsq) = gStratPushHom k σ W q ρ hsq :=
  (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- Stalks of the general comparison and of its adjoint. -/
lemma gStratPushStalk_comp (z : W) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := Y) W) z)).map (gStratPushHom k σ W q ρ hsq).hom ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := Y) W) ((oPush ρ).obj (kX k C)).obj z =
      uStalkTop (zIncl (Bs := Y) W) ((oPush σ).obj (kX k A)) z ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (gStratPullHom k σ W q ρ hsq).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV => ?_
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ V ((zIncl (Bs := Y) W) z) hV (gStratPushHom k σ W q ρ hsq).hom
  have h2 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} (zIncl (Bs := Y) W)
    ((oPush ρ).obj (kX k C)).obj V z hV
  have L : TopCat.Presheaf.germ ((oPush σ).obj (kX k A)).obj V ((zIncl (Bs := Y) W) z) hV ≫
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := Y) W) z)).map (gStratPushHom k σ W q ρ hsq).hom ≫
        TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := Y) W) ((oPush ρ).obj (kX k C)).obj z) =
      (gStratPushHom k σ W q ρ hsq).hom.app (op V) ≫
        TopCat.Presheaf.germ ((oPush ρ).obj (kX k C)).obj ((Opens.map (zIncl (Bs := Y) W)).obj V) z hV :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
  have h3 := germ_uStalkTop (zIncl (Bs := Y) W) ((oPush σ).obj (kX k A)) z V hV
  have h4 := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map (zIncl (Bs := Y) W)).obj V) z hV
    (gStratPullHom k σ W q ρ hsq).hom
  have h5 : (gStratPushHom k σ W q ρ hsq).hom.app (op V) =
      ((oAdj (zIncl (Bs := Y) W)).unit.app ((oPush σ).obj (kX k A))).hom.app (op V) ≫
        (gStratPullHom k σ W q ρ hsq).hom.app (op ((Opens.map (zIncl (Bs := Y) W)).obj V)) :=
    (congrArg (fun t => t.hom.app (op V)) (gStratPullHom_adj k σ W q ρ hsq)).symm
  have R : TopCat.Presheaf.germ ((oPush σ).obj (kX k A)).obj V ((zIncl (Bs := Y) W) z) hV ≫
      (uStalkTop (zIncl (Bs := Y) W) ((oPush σ).obj (kX k A)) z ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (gStratPullHom k σ W q ρ hsq).hom) =
      (gStratPushHom k σ W q ρ hsq).hom.app (op V) ≫
        TopCat.Presheaf.germ ((oPush ρ).obj (kX k C)).obj ((Opens.map (zIncl (Bs := Y) W)).obj V) z hV :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h4).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h5.symm)))))
  exact L.trans R.symm

/-- **Bijectivity of the adjoint comparison on a stalk** is that of the comparison followed by `stalkPushforward`. -/
theorem gStratPullStalk_bijective_iff (z : W) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (gStratPullHom k σ W q ρ hsq).hom) ↔
      Function.Bijective (ConcreteCategory.hom
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := Y) W) z)).map
          (gStratPushHom k σ W q ρ hsq).hom ≫ TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := Y) W)
            ((oPush ρ).obj (kX k C)).obj z)) := by
  have hu : Function.Bijective (uStalkTop (zIncl (Bs := Y) W) ((oPush σ).obj (kX k A)) z) :=
    ConcreteCategory.bijective_of_isIso _
  have e := gStratPushStalk_comp k σ W q ρ hsq z
  have hc : ⇑(ConcreteCategory.hom (uStalkTop (zIncl (Bs := Y) W) ((oPush σ).obj (kX k A)) z ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (gStratPullHom k σ W q ρ hsq).hom)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map (gStratPullHom k σ W q ρ hsq).hom ∘
        uStalkTop (zIncl (Bs := Y) W) ((oPush σ).obj (kX k A)) z :=
    funext fun t => ConcreteCategory.comp_apply _ _ t
  have e2 := funext fun t => (ConcreteCategory.congr_hom e t).trans (congrFun hc t)
  refine Iff.trans ?_ (iff_of_eq (congrArg Function.Bijective e2.symm))
  exact (Function.Bijective.of_comp_iff _ hu).symm

section ideal

variable {m : ℕ} (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (I : Ideal (MvPolynomial (Fin m) ℂ)) {d : ℕ}
  (ν : idealW I → (Fin d → ℂ)) (hνc : Continuous ν) {O : Set (Fin d → ℂ)}

/-- **`i_I^*(σ_* k)` has bijective germ maps on contractible sheets over the covering locus of a projection of
`V(I)`.** -/
theorem idealPull_germ_bijective_on (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hO : IsOpen O) (hcovO : IsCoveringMapOn ν O) (hS : IsSerreFibration (idealProjComp G' I ν hνc (O := O)))
    (V : Opens (TopCat.of (idealW I))) (hVO : (V : Set (idealW I)) ⊆ ν ⁻¹' O)
    [ContractibleSpace (V : Set (idealW I))] (x : idealW I) (hx : x ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))).obj ((oPush (curveSigma G')).obj (kX k A)))) V x hx) := by
  have hbasis : ∀ W' : Opens (TopCat.of (idealW I)), x ∈ W' →
      ∃ V' : Opens (TopCat.of (idealW I)), x ∈ V' ∧ V' ≤ W' ∧ (V' : Set (idealW I)) ⊆ ν ⁻¹' O ∧
        ContractibleSpace (V' : Set (idealW I)) := fun W' hxW' => by
    obtain ⟨V₁, hV₁, hxV₁, hV₁W, hV₁O, hc⟩ := exists_contractible_nbhd hνc hcovO hO (hVO hx) W'.isOpen hxW'
    exact ⟨⟨V₁, hV₁⟩, hxV₁, hV₁W, hV₁O, hc⟩
  refine germ_bijective_of_stalk_bijective
    (gStratPullHom k (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) (idealRho G' I)
      (idealRho_sq G' I)) V
    (fun y hy => (gStratPullStalk_bijective_iff k _ _ _ _ _ y).2
      (idealStratPushStalk_bijective_of_proj G' I ν hνc k hG' hH hcov hO hcovO hS y (hVO hy))) x hx ?_
  exact push_germ_bijective' k (idealRho G' I) (idealRho_serre_of_proj G' I ν hνc hcovO hS)
    (kX k (A ⧸ idealJ G' I)) (Iso.refl _) V hVO x hx hbasis

end ideal

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
