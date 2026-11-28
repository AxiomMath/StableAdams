/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.Model
public import StableAdams.Topology.Sheaves.Cohomology.PullbackComp
public import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalModel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The frame model over the good locus, and transport of `j_!` along an open restriction

* `stalk_unit_bijective_of_isInducing` (generic): for `j` inducing, the unit `H ⟶ j_* j^* H` is bijective on the
  stalks at points of `range j` (`isIso_uStalkTop`, Mathlib `stalkPushforward_iso_of_isInducing`).
* **`jShriekRestrIso`** (generic): let `i : Z ⟶ X` be finite-closed and `j : V ⟶ X` inducing, with every point off
  `range i` in `range j`. An isomorphism `j^* H₁ ≅ j^* H₂` induces `j_! j^* H₁ ≅ j_! j^* H₂`. The proof passes through
  `j_* j^*` and uses the actual unit maps and `isIso_jShriekMap`.
* **`modelIncl_isOpenEmbedding`**: for the frame model, `Pt(W) ⟶ AffPt(S)` is an open
  embedding onto `π̄⁻¹{δ ≠ 0}`, since `Γ(W) = S[1/δ]`.
* **`frameEmbed`**, **`mono_frameEmbed`**: the actual embedding `j_! j^* R ↪ π̄_*(j'_! G)`
  (`jShriekUnit` followed by `π̄_*` of `frameJShriekIso`). It is a monomorphism when `Pt(g)` is
  surjective.
* **`frameJShriekIso`**: for a sheaf `R` on `ℂ^m` and an isomorphism `τ` from the pullback of `R` along
  `Pt(W) ⟶ {δ ≠ 0} ⊆ ℂ^m` to the constant sheaf `G` (as given by `liftIsoConst` on a frame cover), there is
  an actual isomorphism `j'_! j'^*(π̄^* R) ≅ j'_! j'^*(G_{AffPt S})`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {V X Z : TopCat.{0}} (j : V ⟶ X)

/-- **For `j` inducing, `H ⟶ j_* j^* H` is bijective on the stalks along `j`.** -/
theorem stalk_unit_bijective_of_isInducing (hj : IsInducing j) (H : OSh X) (v : V) :
    Function.Bijective ((stalkG (j v)).map (cUnit j H)) := by
  have h := isIso_uStalkTop j H v
  have hp : IsIso (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} j ((oPull j).obj H).obj v) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing (C := AddCommGrpCat.{0}) hj _ v
  have hs : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (j v)).map (cUnit j H).hom) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hp h
  exact (ConcreteCategory.isIso_iff_bijective _).1 hs

variable (i : Z ⟶ X)

/-- **An isomorphism over the open part induces an isomorphism of `j_! j^*`.** -/
def jShriekRestrIso (hi : IsFiniteClosed i) (hj : IsInducing j) (hcov : ∀ y, y ∉ Set.range i → y ∈ Set.range j)
    {H₁ H₂ : OSh X} (θ : (oPull j).obj H₁ ≅ (oPull j).obj H₂) : kernel (cUnit i H₁) ≅ kernel (cUnit i H₂) :=
  have hu : ∀ H : OSh X, IsIso (jShriekMap i (cUnit j H)) := fun H =>
    isIso_jShriekMap i hi (cUnit j H) fun y hy => by
      obtain ⟨v, rfl⟩ := hcov y hy
      exact stalk_unit_bijective_of_isInducing j hj H v
  have hθ : IsIso (jShriekMap i ((oPush j).map θ.hom)) :=
    isIso_jShriekMap i hi _ fun y _ => (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  asIso (jShriekMap i (cUnit j H₁)) ≪≫ asIso (jShriekMap i ((oPush j).map θ.hom)) ≪≫
    (asIso (jShriekMap i (cUnit j H₂))).symm

end generic

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)

include hden in
/-- **`Γ(W) = S[1/δ]`.** -/
theorem isLocalization_model : IsLocalization.Away (modelPoly δ g hS δ) (ZAlg W) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    refine IsUnit.pow n ?_
    exact (IsLocalization.Away.algebraMap_isUnit δ).map (specAlgHom g)
  surj z := by
    obtain ⟨n, hn⟩ := hden z
    refine ⟨(⟨_, hn⟩, ⟨modelPoly δ g hS δ ^ n, n, rfl⟩), ?_⟩
    change z * polyHom δ g δ ^ n = polyHom δ g δ ^ n * z
    exact mul_comm _ _
  exists_of_eq {x y} h := ⟨1, by rw [Subtype.ext h]⟩

include hden in
/-- **`Pt(W) ⟶ AffPt(S)` is an open embedding onto `π̄⁻¹{δ ≠ 0}`.** -/
theorem modelIncl_isOpenEmbedding :
    IsOpenEmbedding (modelIncl S) ∧ Set.range (modelIncl S) = modelMap δ g hS ⁻¹' (complOpen δ : Set _) := by
  have := isLocalization_model δ g hS hden
  obtain ⟨h1, h2⟩ := isOpenEmbedding_comap_away (R := S) (R' := ZAlg W) (modelPoly δ g hS δ)
  have he : (modelIncl S : ptFunctor.obj W → AffPt S) =
      AffPt.comap (IsScalarTower.toAlgHom ℂ S (ZAlg W)) ∘ ptAffHomeo W := rfl
  refine ⟨?_, ?_⟩
  · rw [he]
    exact h1.comp (ptAffHomeo W).isOpenEmbedding
  · rw [he, Set.range_comp, (ptAffHomeo W).range_coe, Set.image_univ, h2]
    ext χ
    change χ (modelPoly δ g hS δ) ≠ 0 ↔ MvPolynomial.eval (AffPt.coordMap (modelPoly δ g hS) χ) δ ≠ 0
    rw [AffPt.apply_q_eq_eval]

include hden in
/-- Every point of `AffPt(S)` off `π̄⁻¹{δ = 0}` is a point of `W`. -/
lemma modelIncl_cov (y : AffPt S)
    (hy : y ∉ Set.range (preIncl (complOpen δ : Set (Fin m → ℂ))ᶜ (modelMap δ g hS))) :
    y ∈ Set.range (modelIncl S) := by
  rw [(modelIncl_isOpenEmbedding δ g hS hden).2]
  by_contra h
  exact hy ⟨⟨y, h⟩, rfl⟩

/-- **The frame trivialization moved to the model**: for a sheaf `R` on `ℂ^m` and an isomorphism `τ` from its
pullback to `Pt(W)` along `Pt(W) ⟶ {δ ≠ 0} ⊆ ℂ^m` to the constant sheaf `G`,
`j'_! j'^*(π̄^* R) ≅ j'_! j'^*(G)` on `AffPt(S)`, with `j'` the inclusion of `π̄⁻¹{δ ≠ 0}`. -/
def frameJShriekIso (R : OSh (TopCat.of (Fin m → ℂ))) (G : AddCommGrpCat.{0})
    (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G) :
    kernel (cUnit (preIncl (complOpen δ : Set (Fin m → ℂ))ᶜ (modelMap δ g hS)) ((oPull (modelMap δ g hS)).obj R)) ≅
      kernel (cUnit (preIncl (complOpen δ : Set (Fin m → ℂ))ᶜ (modelMap δ g hS))
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt S))) AddCommGrpCat.{0}).obj G)) :=
  jShriekRestrIso (modelIncl S) (preIncl _ (modelMap δ g hS))
    (isFiniteClosed_of_isClosedEmbedding
      ((complOpen δ).isOpen.isClosed_compl.preimage (modelMap δ g hS).hom.continuous).isClosedEmbedding_subtypeVal)
    (modelIncl_isOpenEmbedding δ g hS hden).1.isInducing (modelIncl_cov δ g hS hden)
    (((pullCompIso (modelIncl S) (modelMap δ g hS)).app R).symm ≪≫
      eqToIso (by rw [modelIncl_comp δ g hS]) ≪≫ τ ≪≫ (constPullIso (modelIncl S) G).symm)

variable (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ))) (G : AddCommGrpCat.{0})
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj G)

/-- **The actual embedding** `j_! j^* R ⟶ π̄_*(j'_! G)`: the comparison `jShriekUnit` followed by `π̄_*` of
`frameJShriekIso`. -/
def frameEmbed :
    kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R) ⟶
      (oPush (modelMap δ g hS)).obj (kernel (cUnit (preIncl (complOpen δ : Set (Fin m → ℂ))ᶜ (modelMap δ g hS))
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt S))) AddCommGrpCat.{0}).obj G))) :=
  jShriekUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) (modelMap δ g hS)
      (preIncl _ (modelMap δ g hS))
      (isFiniteClosed_of_isClosedEmbedding (complOpen δ).isOpen.isClosed_compl.isClosedEmbedding_subtypeVal)
      (isFiniteClosed_modelMap δ g hS hfin)
      (isFiniteClosed_of_isClosedEmbedding
        ((complOpen δ).isOpen.isClosed_compl.preimage (modelMap δ g hS).hom.continuous).isClosedEmbedding_subtypeVal)
      (preIncl_range (modelMap δ g hS)) R ≫
    (oPush (modelMap δ g hS)).map (frameJShriekIso δ g hS hden R G τ).hom

/-- **The embedding is a monomorphism** when `Pt(g)` is surjective. -/
theorem mono_frameEmbed (hgs : Function.Surjective (ptFunctor.map g)) :
    Mono (frameEmbed δ g hS hden hfin R G τ) := by
  have := frame_jShriekUnit_mono δ g hS hfin hgs R
  unfold frameEmbed
  infer_instance

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
