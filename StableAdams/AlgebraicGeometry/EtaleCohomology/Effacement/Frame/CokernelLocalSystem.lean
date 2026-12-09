/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ModelBoundary
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.FiniteEtaleCoveringMap
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentLift
import StableAdams.Topology.Sheaves.ExtensionByZero.Germ
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.BaseCoordinateCovering
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The frame model over `{δ ≠ 0}`: covering and germ bijectivity

For a frame model of a finite étale `g : W ⟶ Spec ℂ[x]_δ`:

* **`isCoveringMapOn_modelMap`**: `π̄ : AffPt(S) ⟶ ℂ^m` is a covering over `{δ ≠ 0}` (`finite_etale_isCoveringMap`, moved along the open embedding `Pt(W) ↪ AffPt(S)`);
* `bdKer_germ_bijective`: the germ maps of `j'_! G = ker(G ⟶ (bdIncl)_* G)` are bijective on preconnected opens
  whose image lies in `{δ ≠ 0}`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)

include hden in
/-- **`π̄` is a covering over `{δ ≠ 0}`.** -/
theorem isCoveringMapOn_modelMap [AlgebraicGeometry.IsFinite g.left] [Etale g.left] :
    IsCoveringMapOn (modelMap δ g hS) (complOpen δ : Set (Fin m → ℂ)) := by
  have : LocallyOfFiniteType (specOver (Localization.Away δ)).hom := locallyOfFiniteType_away δ
  have hc := (finite_etale_isCoveringMap _ _ g).1.homeomorph_comp (ptAwayHomeo δ)
  have hemb := modelIncl_isOpenEmbedding δ g hS hden
  have h := IsCoveringMapOn.of_isOpenEmbedding (f := modelMap δ g hS)
    (f' := ptAwayHomeo δ ∘ ptFunctor.map g) (modelMap δ g hS).hom.continuous (eX := modelIncl S)
    (eY := Subtype.val) hemb.1 (complOpen δ).isOpen.isOpenEmbedding_subtypeVal
    (by rw [hemb.2, Subtype.range_coe])
    (fun w => (congrArg (fun f => f w) (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
      (modelIncl_comp δ g hS))).trans rfl)
    (isCoveringMap_iff_isCoveringMapOn_univ.1 hc)
  rwa [Set.image_univ, Subtype.range_coe] at h

/-- **The germ maps of `j'_! G` are bijective on preconnected opens over `{δ ≠ 0}`.** -/
theorem bdKer_germ_bijective (G : AddCommGrpCat.{0}) (V : Opens (TopCat.of (AffPt S)))
    (hV : modelMap δ g hS '' (V : Set (AffPt S)) ⊆ (complOpen δ : Set (Fin m → ℂ)))
    (hpc : IsPreconnected (V : Set (AffPt S))) (y : AffPt S) (hy : y ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ (kernel (restrC (bdIncl δ g hS) G)).obj V y hy) :=
  kernel_germ_bijective V (restrC (bdIncl δ g hS) G) (subsingleton_push_sections V (bdIncl δ g hS)
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt (S ⧸ bdIdeal δ g hS)))) AddCommGrpCat.{0}).obj G)
      fun z hz hr =>
      (range_bdIncl δ g hS z).1 hr (hV ⟨z, hz, rfl⟩))
    (fun y' hy' => const_germ_bijective V G hpc y' hy') y hy

variable (G : AddCommGrpCat.{0})

variable (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ)))
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
