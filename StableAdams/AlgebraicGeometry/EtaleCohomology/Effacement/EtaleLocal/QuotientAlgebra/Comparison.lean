/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.FiniteDescent
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.QuotientAlgebra.Basic
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] CategoryTheory.Abelian.Ext.instAddCommGroup

/-!
# `EtKill`, `QuotKillE` and `EtKillAt`

* `etale_quot_of_etale`: for `P → R'` étale and `t ∈ P`, `R' ⧸ (t)` is étale over `P ⧸ (t)`
  (Mathlib `quotIdealMapEquivQuotTensor`, base change).
* **`etKillAt_of_etKill`**: `EtKill F n` on `ℂ^m` gives `EtKillAt ℂ[x] (polyH^* F) n`. The
  `ℂ`-structures of the étale neighbourhoods are identified by `Algebra.algebra_ext`.
* **`quotKillE_of_etKillAt`**: `EtKillAt (ℂ[x] ⧸ (δ)) (qMap^* G) n` gives `QuotKillE δ G n`. Here `R' ⧸ (δ)` is étale
  over `ℂ[x] ⧸ (δ)` and `qMap` factors through `AffPt(ℂ[x] ⧸ (δ))`.
* `etKillAt_of_iso`: invariance under isomorphisms of coefficients.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Quotients of étale algebras are étale over the quotient base.** -/
theorem etale_quot_of_etale {P R' : Type} [CommRing P] [CommRing R'] [Algebra P R'] [Algebra.Etale P R'] (t : P) :
    letI : Algebra (P ⧸ Ideal.span {t}) (R' ⧸ Ideal.span {algebraMap P R' t}) :=
      (Ideal.quotientMap _ (algebraMap P R') (by
        rw [Ideal.span_le]
        rintro _ rfl
        exact Ideal.subset_span rfl)).toAlgebra
    Algebra.Etale (P ⧸ Ideal.span {t}) (R' ⧸ Ideal.span {algebraMap P R' t}) := by
  let I : Ideal P := Ideal.span {t}
  have hI : I.map (algebraMap P R') = Ideal.span {algebraMap P R' t} := by
    rw [Ideal.map_span, Set.image_singleton]
  have h1 : Algebra.Etale (P ⧸ I) (R' ⧸ I.map (algebraMap P R')) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R' I).symm
  let e0 : (R' ⧸ I.map (algebraMap P R')) ≃+* (R' ⧸ Ideal.span {algebraMap P R' t}) := Ideal.quotEquivOfEq hI
  let _ : Algebra (P ⧸ Ideal.span {t}) (R' ⧸ Ideal.span {algebraMap P R' t}) :=
    (Ideal.quotientMap _ (algebraMap P R') (by
      rw [Ideal.span_le]
      rintro _ rfl
      exact Ideal.subset_span rfl)).toAlgebra
  let e : (R' ⧸ I.map (algebraMap P R')) ≃ₐ[P ⧸ I] (R' ⧸ Ideal.span {algebraMap P R' t}) :=
    { e0 with
      commutes' := fun q => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        rfl }
  exact Algebra.Etale.of_equiv e

/-- Vanishing of a pullback is detected after composing with an isomorphism of coefficients. -/
private lemma pullTop_eq_zero_of_comp_iso {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {G G' : OSh Y} (κ : G ≅ G') {n : ℕ}
    (z : Ext.{0} (topFree Y) G n) (hk : pullTop g (z.comp (Ext.mk₀ κ.hom) (add_zero n)) = 0) :
    pullTop g z = 0 := by
  rw [pullTop_comp_mk₀] at hk
  exact eq_zero_of_comp_mk₀_iso' ((oPull g).mapIso κ) _ hk

/-- Transport of a class along an isomorphism of coefficients, with the transfer of killing. This and the lemmas
below are stated over arbitrary spaces, so that their instances agree with those of the library lemmas. -/
private lemma exists_transport_iso {Y : TopCat.{0}} {G G' : OSh Y} (κ : G ≅ G') {n : ℕ}
    (z : Ext.{0} (topFree Y) G n) :
    ∃ y : Ext.{0} (topFree Y) G' n, ∀ {W : TopCat.{0}} (f : W ⟶ Y), pullTop f y = 0 → pullTop f z = 0 :=
  ⟨z.comp (Ext.mk₀ κ.hom) (add_zero n), fun f hk => pullTop_eq_zero_of_comp_iso f κ z hk⟩

/-- Transport of a class from `p^* q^* F` to `(p ≫ q)^* F`. -/
private lemma exists_transport_pullComp {X Y Z : TopCat.{0}} (p : X ⟶ Y) (q : Y ⟶ Z) (F : OSh Z) {n : ℕ}
    (z : Ext.{0} (topFree X) ((oPull p).obj ((oPull q).obj F)) n) :
    ∃ y : Ext.{0} (topFree X) ((oPull (p ≫ q)).obj F) n,
      ∀ {W : TopCat.{0}} (f : W ⟶ X), pullTop f y = 0 → pullTop f z = 0 :=
  exists_transport_iso ((pullCompIso p q).app F).symm z

/-- Transport of a class from `r^* F` to `p^* q^* F` for a factorization `p ≫ q = r`. -/
private lemma exists_transport_of_comp_eq {X Y Z : TopCat.{0}} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    (hq : p ≫ q = r) (F : OSh Z) {n : ℕ} (z : Ext.{0} (topFree X) ((oPull r).obj F) n) :
    ∃ y : Ext.{0} (topFree X) ((oPull p).obj ((oPull q).obj F)) n,
      ∀ {W : TopCat.{0}} (f : W ⟶ X), pullTop f y = 0 → pullTop f z = 0 := by
  subst hq
  exact exists_transport_iso ((pullCompIso p q).app F) z

/-- The body of `EtKillAt` for the coefficients `G`, from the same body for the transported coefficients `G'`.
The spaces and maps are abstract, so each side is compared with the corresponding definition once. -/
private lemma exists_tower_pullTop {R' : Type} [CommRing R'] [Algebra ℂ R'] {Y : TopCat.{0}}
    {Y' : ∀ (R'' : Type) [CommRing R''] [Algebra ℂ R''], TopCat.{0}}
    (g : ∀ (R'' : Type) [CommRing R''] [Algebra ℂ R''] [Algebra R' R''] [IsScalarTower ℂ R' R''], Y' R'' ⟶ Y)
    {G G' : OSh Y} {n : ℕ}
    (t : ∀ z : Ext.{0} (topFree Y) G n, ∃ y : Ext.{0} (topFree Y) G' n,
      ∀ {W : TopCat.{0}} (f : W ⟶ Y), pullTop f y = 0 → pullTop f z = 0)
    (h : ∀ (y : Ext.{0} (topFree Y) G' n) (𝔮 : Ideal R') [𝔮.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra ℂ R'') (_ : Algebra R' R'') (_ : IsScalarTower ℂ R' R'')
        (_ : Algebra.Etale R' R'') (Q : Ideal R'') (_ : Q.IsPrime),
        Q.comap (algebraMap R' R'') = 𝔮 ∧ pullTop (g R'') y = 0)
    (z : Ext.{0} (topFree Y) G n) (𝔮 : Ideal R') [𝔮.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra ℂ R'') (_ : Algebra R' R'') (_ : IsScalarTower ℂ R' R'')
      (_ : Algebra.Etale R' R'') (Q : Ideal R'') (_ : Q.IsPrime),
      Q.comap (algebraMap R' R'') = 𝔮 ∧ pullTop (g R'') z = 0 := by
  obtain ⟨y, hy⟩ := t z
  obtain ⟨R'', _, _, _, _, _, Q, _, hQ, hk⟩ := h y 𝔮
  exact ⟨R'', _, _, _, inferInstance, inferInstance, Q, inferInstance, hQ, hy _ hk⟩

/-- The body of `EtKillAt` from the body of `EtKill`. -/
private lemma exists_tower_of_etale_pullTop {R' : Type} [CommRing R'] [Algebra ℂ R'] {Y : TopCat.{0}}
    {Y' : ∀ (R'' : Type) [CommRing R''] [Algebra ℂ R''], TopCat.{0}}
    (g : ∀ (R'' : Type) [CommRing R''] [Algebra ℂ R''] [Algebra R' R''] [IsScalarTower ℂ R' R''], Y' R'' ⟶ Y)
    {G G' : OSh Y} {n : ℕ}
    (t : ∀ z : Ext.{0} (topFree Y) G n, ∃ y : Ext.{0} (topFree Y) G' n,
      ∀ {W : TopCat.{0}} (f : W ⟶ Y), pullTop f y = 0 → pullTop f z = 0)
    (h : ∀ (y : Ext.{0} (topFree Y) G' n) (𝔮 : Ideal R') [𝔮.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (g R'') y = 0))
    (z : Ext.{0} (topFree Y) G n) (𝔮 : Ideal R') [𝔮.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra ℂ R'') (_ : Algebra R' R'') (_ : IsScalarTower ℂ R' R'')
      (_ : Algebra.Etale R' R'') (Q : Ideal R'') (_ : Q.IsPrime),
      Q.comap (algebraMap R' R'') = 𝔮 ∧ pullTop (g R'') z = 0 := by
  obtain ⟨y, hy⟩ := t z
  obtain ⟨R'', _, _, _, Q, _, hQ, hk⟩ := h y 𝔮
  exact letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
    ⟨R'', _, _, _, IsScalarTower.of_algebraMap_eq fun _ => rfl, inferInstance, Q, inferInstance, hQ, hy _ hk⟩

/-- The body of `QuotKillE` from the body of `EtKillAt`. -/
private lemma exists_etale_of_tower_pullTop {C : Type} [CommRing C] [Algebra ℂ C] {Y : TopCat.{0}}
    {Y' : ∀ (E : Type) [CommRing E] [Algebra ℂ E], TopCat.{0}}
    (g : ∀ (E : Type) [CommRing E] [Algebra ℂ E] [Algebra C E] [IsScalarTower ℂ C E], Y' E ⟶ Y)
    {G G' : OSh Y} {n : ℕ}
    (t : ∀ z : Ext.{0} (topFree Y) G n, ∃ y : Ext.{0} (topFree Y) G' n,
      ∀ {W : TopCat.{0}} (f : W ⟶ Y), pullTop f y = 0 → pullTop f z = 0)
    (h : ∀ (y : Ext.{0} (topFree Y) G' n) (𝔮 : Ideal C) [𝔮.IsPrime],
      ∃ (E : Type) (_ : CommRing E) (_ : Algebra ℂ E) (_ : Algebra C E) (_ : IsScalarTower ℂ C E)
        (_ : Algebra.Etale C E) (Q : Ideal E) (_ : Q.IsPrime),
        Q.comap (algebraMap C E) = 𝔮 ∧ pullTop (g E) y = 0)
    (z : Ext.{0} (topFree Y) G n) (𝔮 : Ideal C) [𝔮.IsPrime] :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra C E) (_ : Algebra.Etale C E) (Q : Ideal E) (_ : Q.IsPrime),
      Q.comap (algebraMap C E) = 𝔮 ∧
        (letI : Algebra ℂ E := ((algebraMap C E).comp (algebraMap ℂ C)).toAlgebra
        haveI : IsScalarTower ℂ C E := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (g E) z = 0) := by
  obtain ⟨y, hy⟩ := t z
  obtain ⟨E, _, iC, _, _, _, Q, _, hQ, hk⟩ := h y 𝔮
  have e : iC = ((algebraMap C E).comp (algebraMap ℂ C)).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => by
      rw [IsScalarTower.algebraMap_apply ℂ C E]
      rfl
  subst e
  exact ⟨E, _, _, inferInstance, Q, inferInstance, hQ, hy _ hk⟩

variable {m : ℕ}

/-- **`EtKill` gives `EtKillAt` on the polynomial ring.** -/
theorem etKillAt_of_etKill {F : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} (h : EtKill F n) :
    EtKillAt (MvPolynomial (Fin m) ℂ) ((oPull polyHMap).obj F) n := by
  intro R' _ iC _ _ _
  refine exists_tower_of_etale_pullTop (fun R'' _ _ _ _ => ptHom (IsScalarTower.toAlgHom ℂ R' R''))
    (exists_transport_pullComp (ptHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) R')) polyHMap F) ?_
  have e : iC = ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => by
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin m) ℂ) R']
      rfl
  subst e
  exact h R'

variable (δ : MvPolynomial (Fin m) ℂ)

/-- **`EtKillAt` on `ℂ[x] ⧸ (δ)` gives `QuotKillE`.** -/
theorem quotKillE_of_etKillAt (G : OSh (TopCat.of (zSet δ))) {n : ℕ}
    (h : EtKillAt (MvPolynomial (Fin m) ℂ ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) δ})
      ((oPull (qMap δ (MvPolynomial (Fin m) ℂ))).obj G) n) : QuotKillE δ G n := by
  intro R' _ _ _
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (MvPolynomial (Fin m) ℂ ⧸
      Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) δ})
      (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) :=
    (Ideal.quotientMap _ (algebraMap (MvPolynomial (Fin m) ℂ) R') (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span rfl)).toAlgebra
  have : @IsScalarTower ℂ
      (MvPolynomial (Fin m) ℂ ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) δ})
      (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale
      (MvPolynomial (Fin m) ℂ ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) δ})
      (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) :=
    etale_quot_of_etale (P := MvPolynomial (Fin m) ℂ) (R' := R')
      (algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) δ)
  have hq : ptHom (IsScalarTower.toAlgHom ℂ
      (MvPolynomial (Fin m) ℂ ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) δ})
      (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ})) ≫ qMap δ (MvPolynomial (Fin m) ℂ) =
      qMap δ R' := by
    ext χ
    rfl
  exact (exists_etale_of_tower_pullTop
    (fun E _ _ _ _ =>
      ptHom (IsScalarTower.toAlgHom ℂ (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) E))
    (exists_transport_of_comp_eq hq G) (h (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ})) :)

/-- `EtKillAt` is invariant under isomorphisms of coefficient sheaves. -/
theorem etKillAt_of_iso {A : Type} [CommRing A] [Algebra ℂ A] {F F' : OSh (TopCat.of (AffPt A))} (e : F ≅ F')
    {n : ℕ} (h : EtKillAt A F n) : EtKillAt A F' n := by
  intro R' _ _ _ _ _
  exact exists_tower_pullTop (fun R'' _ _ _ _ => ptHom (IsScalarTower.toAlgHom ℂ R' R''))
    (exists_transport_iso ((oPull (ptHom (IsScalarTower.toAlgHom ℂ A R'))).mapIso e.symm)) (h R')

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
