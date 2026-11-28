/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BaseCoordinateChange
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.StratifiedLocalSystem
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.CoveringLocusLocalSystem
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `npPush` as the direct image along the coordinate-changed projection of `{δ = 0}`

* `pullEquivOfIso σ`: for a homeomorphism `σ : X ≅ Y`, `σ^*` is an equivalence `OSh Y ≌ OSh X`.
* `pushIsoPull σ : σ_* ≅ (σ⁻¹)^*`, by uniqueness of right adjoints.
* `polyH_eval`, `qMapIso δ`: `qMap` on `ℂ[x] ⧸ (δ)` is a homeomorphism onto `{δ = 0}` (`zeroHomeo`,
  `polyH`).
* `ptIsoOfAlgEquiv`: complex points of isomorphic algebras.
* `zBaseMap δ T : {δ = 0} → {T δ = 0}`, `z ↦ baseMap T z`, with `zBaseMap_mem`.
* **`npPushTailIso`**: `npPush δ T F ≅ (ν_{T δ} ∘ zBaseMap δ T)_* (F|_{δ = 0})`, for the projection
  `ν_{T δ} = tailHom (T δ) : {T δ = 0} → ℂ^{m'}` of the stratum machinery. Every pullback
  along a homeomorphism becomes a pushforward (`pushIsoPull`), pushforwards compose definitionally, and the composite
  map is identified pointwise.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X Y : TopCat.{0}}

/-- **Pullback along a homeomorphism is an equivalence of sheaf categories.** -/
def pullEquivOfIso (σ : X ≅ Y) : OSh Y ≌ OSh X :=
  CategoryTheory.Equivalence.mk (oPull σ.hom) (oPull σ.inv)
    ((pullIdIso Y).symm ≪≫ eqToIso (by rw [σ.inv_hom_id]) ≪≫ pullCompIso σ.inv σ.hom)
    ((pullCompIso σ.hom σ.inv).symm ≪≫ eqToIso (by rw [σ.hom_inv_id]) ≪≫ pullIdIso X)

/-- **Pushforward along a homeomorphism is pullback along its inverse.** -/
def pushIsoPull (σ : X ≅ Y) : oPush σ.hom ≅ oPull σ.inv :=
  (oAdj σ.hom).rightAdjointUniq (pullEquivOfIso σ).toAdjunction

end StableAdams.EtaleHomotopyType.ConstructibleEffacement

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open MvPolynomial StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)

lemma polyH_eval (χ : AffPt (MvPolynomial (Fin (m' + 1)) ℂ)) (p : MvPolynomial (Fin (m' + 1)) ℂ) :
    MvPolynomial.eval (polyH (m' + 1) χ) p = χ p := by
  change MvPolynomial.eval (fun i => χ (X i)) p = χ p
  conv_rhs => rw [MvPolynomial.aeval_unique χ]
  rw [← MvPolynomial.coe_aeval_eq_eval]
  rfl

/-- **`qMap` on `ℂ[x] ⧸ (δ)` is a homeomorphism onto `{δ = 0}`.** -/
def qMapIso : TopCat.of (AffPt (MvPolynomial (Fin (m' + 1)) ℂ ⧸
      Ideal.span {algebraMap (MvPolynomial (Fin (m' + 1)) ℂ) (MvPolynomial (Fin (m' + 1)) ℂ) δ})) ≅
    TopCat.of (zSet δ) :=
  TopCat.isoOfHomeo ((zeroHomeo _ _).trans ((polyH (m' + 1)).subtype fun χ => by
    change χ δ = 0 ↔ ¬ (MvPolynomial.eval (polyH (m' + 1) χ) δ ≠ 0)
    rw [polyH_eval, not_not]))

lemma qMapIso_hom : (qMapIso δ).hom = qMap δ (MvPolynomial (Fin (m' + 1)) ℂ) := rfl

/-- Points of isomorphic algebras. -/
def ptIsoOfAlgEquiv {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A ≃ₐ[ℂ] B) :
    TopCat.of (AffPt B) ≅ TopCat.of (AffPt A) where
  hom := ptHom (φ : A →ₐ[ℂ] B)
  inv := ptHom (φ.symm : B →ₐ[ℂ] A)
  hom_inv_id := by
    ext χ b
    change χ (φ (φ.symm b)) = χ b
    rw [AlgEquiv.apply_symm_apply]
  inv_hom_id := by
    ext χ a
    change χ (φ.symm (φ a)) = χ a
    rw [AlgEquiv.symm_apply_apply]

lemma zBaseMap_mem (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ) (z : zSet δ) :
    baseMap T z.1 ∈ zeroSet (T δ) := by
  change MvPolynomial.eval (baseMap T z.1) (T δ) = 0
  rw [eval_baseMap, AlgEquiv.symm_apply_apply]
  exact not_not.1 z.2

/-- The coordinate change `z ↦ baseMap T z` from `{δ = 0}` to `{T δ = 0}`. -/
def zBaseMap (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ) :
    TopCat.of (zSet δ) ⟶ TopCat.of (zeroSet (T δ)) :=
  TopCat.ofHom ⟨fun z => ⟨baseMap T z.1, zBaseMap_mem δ T z⟩,
    ((continuous_baseMap T).comp continuous_subtype_val).subtype_mk _⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- **`npPush` is the direct image along the coordinate-changed projection of `{δ = 0}`.** -/
def npPushTailIso (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ)
    (F : OSh (TopCat.of (Fin (m' + 1) → ℂ))) :
    npPush δ T F ≅ (oPush (zBaseMap δ T ≫ tailHom (T δ))).obj
      ((oPull (zIncl (Bs := TopCat.of (Fin (m' + 1) → ℂ)) (zSet δ))).obj F) := by
  let _ : Algebra (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
    (((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp (rename Fin.succ) :
      MvPolynomial (Fin m') ℂ →ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :
      MvPolynomial (Fin m') ℂ →+* MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
    IsScalarTower.of_algebraMap_eq fun c => ((((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp
      (rename Fin.succ)).commutes c).symm)
  let π := ptHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m') ℂ)
    (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}))
  let qI := qMapIso δ
  let cI := ptIsoOfAlgEquiv (quotCoordEquiv δ T)
  let X0 := (oPull (zIncl (Bs := TopCat.of (Fin (m' + 1) → ℂ)) (zSet δ))).obj F
  have hmap : qI.inv ≫ cI.inv ≫ π ≫ polyHMap = zBaseMap δ T ≫ tailHom (T δ) := by
    rw [← cancel_epi qI.hom, Iso.hom_inv_id_assoc]
    ext χ j
    change χ ((quotCoordEquiv δ T).symm (Ideal.Quotient.mk _ (rename Fin.succ (X j)))) =
      MvPolynomial.eval (fun i => χ (Ideal.Quotient.mk _ (X i))) (T.symm (X j.succ))
    rw [rename_X]
    have hs : (quotCoordEquiv δ T).symm (Ideal.Quotient.mk _ (X j.succ)) =
        Ideal.Quotient.mk _ (T.symm (X j.succ)) := by
      apply (quotCoordEquiv δ T).injective
      rw [AlgEquiv.apply_symm_apply]
      change _ = Ideal.Quotient.mk _ (T (T.symm (X j.succ)))
      rw [AlgEquiv.apply_symm_apply]
    rw [hs]
    exact (polyH_eval ((χ : _ →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ _)) _).symm
  have e1 : (oPull (qMap δ (MvPolynomial (Fin (m' + 1)) ℂ))).obj X0 ≅ (oPush qI.inv).obj X0 :=
    ((pushIsoPull qI.symm).app X0).symm
  have e2 : (oPull cI.hom).obj ((oPush qI.inv).obj X0) ≅ (oPush cI.inv).obj ((oPush qI.inv).obj X0) :=
    ((pushIsoPull cI.symm).app _).symm
  have e3 := ((pushIsoPull (polyHIso m')).app ((oPush π).obj ((oPush cI.inv).obj ((oPush qI.inv).obj X0)))).symm
  refine (oPull (polyHIso m').inv).mapIso ((oPush π).mapIso ((oPull cI.hom).mapIso e1 ≪≫ e2)) ≪≫ e3 ≪≫ ?_
  exact eqToIso (by rw [← hmap]; rfl)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
