/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ExtensionByZero.FiniteDirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.AffineScheme
public import StableAdams.Topology.Sheaves.Leray.R1ComponentRestriction
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteEtalePullback
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentLift
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalModel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The finite model of a frame cover over the whole base

Let `g : W ⟶ Spec ℂ[x]_δ` be a finite morphism with `W` affine over `ℂ`, for example an algebraic frame cover.
This file builds the actual finite map `π̄ : AffPt(S) ⟶ ℂ^m` extending `Pt(W) ⟶ {δ ≠ 0}`
over the whole base, and the actual `j_!`-comparison along it.

* `specAlgHom`, `affPtEquiv_comap_specAlgHom`, **`ptAwayHomeo_map_coe`**: for `g : W ⟶ Spec A`, the points of `W`
  map to `Spec A` through the ring map `A ⟶ Γ(W)`. Over `ℂ[x]_δ` this gives the coordinates of `Pt(g)`.
* `polyHom`, `specAlgHom_finite`, **`exists_frame_model`**: there is a `ℂ`-subalgebra `S ⊆ Γ(W)`, finite over `ℂ[x]`,
  with `Γ(W) = S[1/δ]` (`exists_finite_model`).
* `modelPoly`, **`modelMap`** `= π̄`, **`isFiniteClosed_modelMap`**: `π̄` is finite-closed.
* `modelIncl`, **`modelIncl_comp`**: `Pt(W) ⟶ AffPt(S)` lies over `Pt(g) : Pt(W) ⟶ {δ ≠ 0}`.
* **`modelMap_surj`**: `π̄` hits every point of `{δ ≠ 0}` when `Pt(g)` is surjective.
* **`frame_jShriekUnit_mono`**: the actual comparison
  `j_! j^* H ⟶ π̄_*(j'_! j'^*(π̄^* H))` is a monomorphism, for every sheaf `H` on `ℂ^m`, with
  `j : {δ ≠ 0} ⊆ ℂ^m` and `j' : π̄⁻¹{δ ≠ 0} ⊆ AffPt(S)`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The ring map `A ⟶ Γ(W)` of a morphism `W ⟶ Spec A` over `ℂ`. -/
def specAlgHom {A : Type} [CommRing A] [Algebra ℂ A] {W : Over SpecC} [IsAffine W.left] (g : W ⟶ specOver A) :
    A →ₐ[ℂ] ZAlg W where
  toRingHom := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop).hom
  commutes' c := by
    have h : CommRingCat.ofHom (algebraMap ℂ A) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop =
        affCoef W := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, affCoef, Spec.map_preimage, ← Scheme.isoSpec_Spec_inv,
        Scheme.isoSpec_inv_naturality, Category.assoc]
      congr 1
      exact Over.w g
    exact congrArg (fun φ => φ.hom c) h

/-- **The points of `W` over `Spec A` are read through `A ⟶ Γ(W)`.** -/
theorem affPtEquiv_comap_specAlgHom {A : Type} [CommRing A] [Algebra ℂ A] {W : Over SpecC} [IsAffine W.left]
    (g : W ⟶ specOver A) (w : ptFunctor.obj W) :
    affPtEquiv A (AffPt.comap (specAlgHom g) (ptAffHomeo W w)) = ptFunctor.map g w := by
  have key : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (y : Pt (specStr B)),
      affPtEquiv B ((affPtHomeomorph B).symm y) = y := fun B _ _ y => by
    rw [affPtHomeomorph_symm_eq, Equiv.apply_symm_apply]
  rw [affPtEquiv_comap]
  unfold ptAffHomeo
  erw [Homeomorph.trans_apply, key]
  apply Subtype.ext
  change (w.1 ≫ W.left.isoSpec.hom) ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop) =
    w.1 ≫ g.left
  rw [Spec.map_comp, Category.assoc, ← Category.assoc W.left.isoSpec.hom, Scheme.isoSpec_hom_naturality,
    Category.assoc]
  erw [Scheme.isoSpec_Spec_hom]
  rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  erw [Category.comp_id]

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ)

/-- **The coordinates of the image of a point of `W ⟶ Spec ℂ[x]_δ`.** -/
theorem ptAwayHomeo_map_coe {W : Over SpecC} [IsAffine W.left] (g : W ⟶ specOver (Localization.Away δ))
    (w : ptFunctor.obj W) :
    (ptAwayHomeo δ (ptFunctor.map g w)).1 =
      AffPt.coordMap ((specAlgHom g).comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ)
        (Localization.Away δ))) (ptAffHomeo W w) := by
  have h : (affPtHomeomorph (Localization.Away δ)).symm (ptFunctor.map g w) =
      AffPt.comap (specAlgHom g) (ptAffHomeo W w) := by
    erw [affPtHomeomorph_symm_eq, ← affPtEquiv_comap_specAlgHom g w, Equiv.symm_apply_apply]
  unfold ptAwayHomeo
  erw [Homeomorph.trans_apply, h]
  rfl

variable {W : Over SpecC} [IsAffine W.left] (g : W ⟶ specOver (Localization.Away δ))

/-- `ℂ[x] ⟶ Γ(W)` through `ℂ[x]_δ`. -/
abbrev polyHom : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ZAlg W :=
  (specAlgHom g).comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) (Localization.Away δ))

/-- `Γ(W)` is finite over `ℂ[x]_δ` when `g` is finite. -/
theorem specAlgHom_finite [IsFinite g.left] : (specAlgHom g : Localization.Away δ →+* ZAlg W).Finite :=
  RingHom.Finite.comp (Scheme.Hom.finite_appTop g.left)
    (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.surjective)

set_option linter.style.haveILetI false in
/-- **A finite `ℂ[x]`-model of `Γ(W)`**: a `ℂ`-subalgebra `S ⊆ Γ(W)` containing the image of `ℂ[x]`, finite over
`ℂ[x]`, with `δ^n d ∈ S` for every `d ∈ Γ(W)` and some `n`. -/
theorem exists_frame_model [IsFinite g.left] :
    ∃ (S : Subalgebra ℂ (ZAlg W)) (hS : (polyHom δ g).range ≤ S),
      ((polyHom δ g).codRestrict S (fun x => hS ⟨x, rfl⟩) : MvPolynomial (Fin m) ℂ →+* S).Finite ∧
      ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S := by
  letI : Algebra (Localization.Away δ) (ZAlg W) := (specAlgHom g : Localization.Away δ →+* ZAlg W).toAlgebra
  letI : Algebra (MvPolynomial (Fin m) ℂ) (ZAlg W) := (polyHom δ g : MvPolynomial (Fin m) ℂ →+* ZAlg W).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin m) ℂ) (Localization.Away δ) (ZAlg W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite (Localization.Away δ) (ZAlg W) := specAlgHom_finite δ g
  haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) (ZAlg W) :=
    IsScalarTower.of_algebraMap_eq fun c => ((polyHom δ g).commutes c).symm
  obtain ⟨S₀, hfin, hS₀⟩ := exists_finite_model (B := MvPolynomial (Fin m) ℂ) δ (D := ZAlg W)
  refine ⟨S₀.restrictScalars ℂ, fun _ ⟨b, hb⟩ => hb ▸ S₀.algebraMap_mem b, ?_, fun d => hS₀ d⟩
  have h : (algebraMap (MvPolynomial (Fin m) ℂ) S₀).Finite := RingHom.finite_algebraMap.2 hfin
  exact h

variable {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)

/-- `ℂ[x] ⟶ S`. -/
abbrev modelPoly : MvPolynomial (Fin m) ℂ →ₐ[ℂ] S := (polyHom δ g).codRestrict S fun x => hS ⟨x, rfl⟩

/-- **The finite model map** `π̄ : AffPt(S) ⟶ ℂ^m`. -/
def modelMap : TopCat.of (AffPt S) ⟶ TopCat.of (Fin m → ℂ) :=
  TopCat.ofHom ⟨AffPt.coordMap (modelPoly δ g hS), StableAdams.AlgebraicPermutativeCategories.HigherKilling.continuous_coordMap⟩

/-- **`π̄` is finite-closed.** -/
theorem isFiniteClosed_modelMap (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite) :
    IsFiniteClosed (modelMap δ g hS) := by
  have : T2Space (AffPt S) := AffPt.isEmbedding_eval.t2Space
  exact IsFiniteClosed.of_t2 (isProperMap_coordMap hfin).isClosedMap (finite_fibre_coordMap hfin)

/-- The points of `W` as points of the model: `w ↦ (Γ(W) ⟶ ℂ)|_S`. -/
def modelIncl (S : Subalgebra ℂ (ZAlg W)) : ptFunctor.obj W ⟶ TopCat.of (AffPt S) :=
  TopCat.ofHom ⟨fun w => AffPt.comap S.val (ptAffHomeo W w),
    (AffPt.continuous_comap S.val).comp (ptAffHomeo W).continuous⟩

/-- **The model inclusion lies over `Pt(g)`.** -/
theorem modelIncl_comp : modelIncl S ≫ modelMap δ g hS =
    ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ) := by
  ext w : 1
  exact (ptAwayHomeo_map_coe δ g w).symm

/-- **`π̄` hits every point of `{δ ≠ 0}`** when `Pt(g)` is surjective. -/
theorem modelMap_surj (hgs : Function.Surjective (ptFunctor.map g)) (y : Fin m → ℂ)
    (hy : y ∈ (complOpen δ : Set (Fin m → ℂ))) : y ∈ Set.range (modelMap δ g hS) := by
  obtain ⟨w, hw⟩ := hgs ((ptAwayHomeo δ).symm ⟨y, hy⟩)
  refine ⟨modelIncl S w, ?_⟩
  have h := congrArg (fun f => f w) (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (modelIncl_comp δ g hS))
  refine h.trans ?_
  change ((ptAwayHomeo δ) (ptFunctor.map g w)).1 = y
  rw [hw, Homeomorph.apply_symm_apply]

/-- **The actual `j_!`-comparison along the frame model is a monomorphism.** -/
theorem frame_jShriekUnit_mono (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
    (hgs : Function.Surjective (ptFunctor.map g)) (H : OSh (TopCat.of (Fin m → ℂ))) :
    Mono (jShriekUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) (modelMap δ g hS)
      (preIncl _ (modelMap δ g hS))
      (isFiniteClosed_of_isClosedEmbedding (complOpen δ).isOpen.isClosed_compl.isClosedEmbedding_subtypeVal)
      (isFiniteClosed_modelMap δ g hS hfin)
      (isFiniteClosed_of_isClosedEmbedding
        ((complOpen δ).isOpen.isClosed_compl.preimage (modelMap δ g hS).hom.continuous).isClosedEmbedding_subtypeVal)
      (preIncl_range (modelMap δ g hS)) H) :=
  mono_jShriekUnit_closed (complOpen δ).isOpen.isClosed_compl (modelMap δ g hS) (isFiniteClosed_modelMap δ g hS hfin)
    (fun y hy => modelMap_surj δ g hS hgs y (not_not.1 hy)) H

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
