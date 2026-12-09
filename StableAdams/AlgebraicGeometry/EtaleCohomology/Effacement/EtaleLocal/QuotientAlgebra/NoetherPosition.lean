/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.FiniteDescent
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.QuotientAlgebra.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.QuotientAlgebra.Comparison
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.FiniteClosedStratum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `QuotKillE` through a coordinate change into Noether position

* `etKillAt_of_algEquiv`: `EtKillAt` transports along `ℂ`-algebra isomorphisms of the base.
* `finite_quot_of_np`: if `δ` is in Noether position for `x₀`, then `ℂ[x₀, …, x_{m'}] ⧸ (δ)` is finite over
  `ℂ[x₁, …, x_{m'}]` (`finite_rename_succ_of_np`).
* `quotCoordEquiv δ T : ℂ[x] ⧸ (δ) ≃ ℂ[x] ⧸ (T δ)` for an automorphism `T`.
* **`quotKillE_of_coordChange`**: for an automorphism `T` putting `δ` in Noether position (Algebra
  `NP.exists_noetherPos` provides one for every `δ ≠ 0`), `QuotKillE δ G n` follows from `EtKill F' n` for any sheaf
  `F'` on `ℂ^{m'}` whose pullback to `AffPt ℂ[y]` is the finite pushforward of the transported coefficients of `G`.
  This combines `etKillAt_of_finite` and `quotKillE_of_etKillAt`. No coordinate hypothesis on `δ`
  remains apart from the choice of `T`.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic MvPolynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

set_option maxHeartbeats 1000000 in
/-- **`EtKillAt` transports along isomorphisms of the base.** -/
theorem etKillAt_of_algEquiv {A A' : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A']
    (φ : A ≃ₐ[ℂ] A') {F : OSh (TopCat.of (AffPt A))} {n : ℕ} (h : EtKillAt A F n) :
    EtKillAt A' ((oPull (ptHom (φ : A →ₐ[ℂ] A'))).obj F) n := by
  intro R' _ _ _ _ _ z 𝔮 _
  let _ : Algebra A R' := ((algebraMap A' R').comp (φ : A →+* A')).toAlgebra
  have : IsScalarTower ℂ A R' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ R' c = algebraMap A' R' (φ (algebraMap ℂ A c))
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply ℂ A' R']
  let _ : Algebra A A' := (φ : A →+* A').toAlgebra
  have : Algebra.Etale A A' := Algebra.Etale.of_equiv
    ({ φ with commutes' := fun _ => rfl } : A ≃ₐ[A] A')
  have : @IsScalarTower A A' R' Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale A R' := Algebra.Etale.comp A A' R'
  have hc : ptHom (IsScalarTower.toAlgHom ℂ A R') =
      ptHom (IsScalarTower.toAlgHom ℂ A' R') ≫ ptHom (φ : A →ₐ[ℂ] A') := by
    ext χ a
    rfl
  let κ : (oPull (ptHom (IsScalarTower.toAlgHom ℂ A' R'))).obj ((oPull (ptHom (φ : A →ₐ[ℂ] A'))).obj F) ≅
      (oPull (ptHom (IsScalarTower.toAlgHom ℂ A R'))).obj F :=
    ((pullCompIso _ _).app F).symm ≪≫ eqToIso (by rw [hc])
  obtain ⟨R'', i1, i2, i3, i4, i5, Q, hQ, hQc, hk⟩ := h R' (z.comp (Ext.mk₀ κ.hom) (add_zero n)) 𝔮
  refine ⟨R'', i1, i2, i3, i4, i5, Q, hQ, hQc, ?_⟩
  rw [pullTop_comp_mk₀] at hk
  exact eq_zero_of_comp_mk₀_iso' ((oPull _).mapIso κ) _ hk

/-- **Noether position gives a finite base.** If the leading coefficient of `δ` in the first variable is a unit,
`ℂ[x₀, …, x_{m'}] ⧸ (δ)` is finite over `ℂ[x₁, …, x_{m'}]`. -/
theorem finite_quot_of_np {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)
    (hδ : IsUnit (finSuccEquiv ℂ m' δ).leadingCoeff) :
    (((Ideal.Quotient.mkₐ ℂ (Ideal.span {δ})).comp (rename Fin.succ) :
      MvPolynomial (Fin m') ℂ →ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {δ}) :
      MvPolynomial (Fin m') ℂ →+* MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {δ}).Finite :=
  finite_rename_succ_of_np (Ideal.Quotient.mkₐ ℂ (Ideal.span {δ}))
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) δ
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)) hδ

/-- The coordinate change `ℂ[x] ⧸ (δ) ≃ ℂ[x] ⧸ (T δ)`. -/
def quotCoordEquiv {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) (T : MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ) :
    (MvPolynomial (Fin m) ℂ ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) δ}) ≃ₐ[ℂ]
      MvPolynomial (Fin m) ℂ ⧸ Ideal.span {T δ} :=
  Ideal.quotientEquivAlg _ _ T (by
    rw [Ideal.map_span, Set.image_singleton]
    rfl)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- **`QuotKillE` after a coordinate change into Noether position.** Let `T` be an automorphism of `ℂ[x₀, …, x_{m'}]`
putting `δ` in Noether position (`IsUnit` leading coefficient of `T δ` in `x₀`), so that `ℂ[x] ⧸ (T δ)` is finite
over `ℂ[x₁, …, x_{m'}]`. If `F'` on `ℂ^{m'}` pulls back to the finite pushforward of the transported coefficients of
`G`, then `EtKill F' n` gives `QuotKillE δ G n`. -/
theorem quotKillE_of_coordChange {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)
    (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ)
    (hT : IsUnit (finSuccEquiv ℂ m' (T δ)).leadingCoeff) (G : OSh (TopCat.of (zSet δ)))
    (F' : OSh (TopCat.of (Fin m' → ℂ))) {n : ℕ}
    (e : letI : Algebra (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
        (((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp (rename Fin.succ) :
          MvPolynomial (Fin m') ℂ →ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :
          MvPolynomial (Fin m') ℂ →+* MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}).toAlgebra
      haveI : IsScalarTower ℂ (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
        IsScalarTower.of_algebraMap_eq fun c => ((((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp
          (rename Fin.succ)).commutes c).symm)
      (oPull polyHMap).obj F' ≅ (oPush (ptHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m') ℂ)
        (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ})))).obj
          ((oPull (ptHom (quotCoordEquiv δ T : _ →ₐ[ℂ] _))).obj
            ((oPull (qMap δ (MvPolynomial (Fin (m' + 1)) ℂ))).obj G)))
    (h : EtKill F' n) : QuotKillE δ G n := by
  let B := MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}
  let _ : Algebra (MvPolynomial (Fin m') ℂ) B :=
    (((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp (rename Fin.succ) :
      MvPolynomial (Fin m') ℂ →ₐ[ℂ] B) : MvPolynomial (Fin m') ℂ →+* B).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m') ℂ) B :=
    IsScalarTower.of_algebraMap_eq fun c => ((((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp
      (rename Fin.succ)).commutes c).symm)
  have : Module.Finite (MvPolynomial (Fin m') ℂ) B := RingHom.finite_algebraMap.1 (finite_quot_of_np (T δ) hT)
  let φ := quotCoordEquiv δ T
  let X := (oPull (qMap δ (MvPolynomial (Fin (m' + 1)) ℂ))).obj G
  have hB : EtKillAt B ((oPull (ptHom φ.toAlgHom)).obj X) n :=
    etKillAt_of_finite _ (etKillAt_of_iso e (etKillAt_of_etKill h))
  have h2 := etKillAt_of_algEquiv φ.symm hB
  have hid : ptHom φ.symm.toAlgHom ≫ ptHom φ.toAlgHom = 𝟙 _ := by
    ext χ a
    change χ (φ.symm (φ a)) = χ a
    rw [AlgEquiv.symm_apply_apply]
  let κ : (oPull (ptHom φ.symm.toAlgHom)).obj ((oPull (ptHom φ.toAlgHom)).obj X) ≅ X :=
    ((pullCompIso _ _).app X).symm ≪≫ eqToIso (by rw [hid]) ≪≫ (pullIdIso _).app X
  exact quotKillE_of_etKillAt δ G (etKillAt_of_iso κ h2)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
