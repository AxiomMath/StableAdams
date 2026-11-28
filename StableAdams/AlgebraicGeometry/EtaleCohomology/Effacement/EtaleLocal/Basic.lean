/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.FiniteDirectImagePullback
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
public import StableAdams.Topology.Sheaves.Cohomology.PullbackComp
public import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
public import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base-étale-local killing on every étale neighbourhood of `ℂ^m`

* **`EtKill F n`**: for every étale `ℂ[x] → R'`, every degree-`n` class with coefficients in the pullback of `F` to
  `AffPt R'` dies after a further étale `R' → R''`, with a prime of `R''` over any given prime of `R'`.
* `etPt_tower`: the point maps of a tower compose.
* **`etKill_push`**: under `IHk p (m + 1)`, `EtKill` holds in every positive degree for the finite pushforward of
  `𝔽_p` from any `A` finite over `ℂ[x]` (`pulledStageKill_ihk`).
* **`etKill_of_iso`**: `EtKill` is invariant under isomorphism.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
 StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- Monotonicity of the étale-neighbourhood existential in its final clause. Both clauses and the implication are
the components of one family, so that they are checked together. -/
private lemma exists_etale_imp {R : Type} [CommRing R] {𝔮 : Ideal R}
    (T : ∀ (R' : Type) [CommRing R'] [Algebra R R'], (p : Prop) ×' (q : Prop) ×' (p → q))
    (H : ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧ (T R').1) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧ (T R').2.1 := by
  obtain ⟨R', i1, i2, i3, Q, hQ, hQc, hk⟩ := H
  exact ⟨R', i1, i2, i3, Q, hQ, hQc, (T R').2.2 hk⟩

/-- Two successive étale neighbourhoods compose to one, with the final clause given by the two stages. The
clauses and the implication are the components of one family, so that they are checked together. -/
private lemma exists_etale_trans {R : Type} [CommRing R] {𝔮 : Ideal R}
    {P : ∀ (R'' : Type) [CommRing R''] [Algebra R R''], Prop}
    (T : ∀ (R' : Type) [CommRing R'] [Algebra R R'], (p : Prop) ×' ∀ (R'' : Type) [CommRing R''] [Algebra R' R''],
      (q : Prop) ×' (p → q → @P R'' _ ((algebraMap R' R'').comp (algebraMap R R')).toAlgebra))
    (H₁ : ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R')
      (_ : Q.IsPrime), Q.comap (algebraMap R R') = 𝔮 ∧ (T R').1)
    (H₂ : ∀ (R' : Type) [CommRing R'] [Algebra R R'] [Algebra.Etale R R'] (Q : Ideal R') [Q.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q' : Ideal R'')
        (_ : Q'.IsPrime), Q'.comap (algebraMap R' R'') = Q ∧ ((T R').2 R'').1) :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R R'') (_ : Algebra.Etale R R'') (Q : Ideal R'') (_ : Q.IsPrime),
      Q.comap (algebraMap R R'') = 𝔮 ∧ P R'' := by
  obtain ⟨R', _, _, _, Q, _, hQc, h1⟩ := H₁
  obtain ⟨R'', _, _, _, Q', hQ', hQ'c, h2⟩ := H₂ R' Q
  let _ : Algebra R R'' := ((algebraMap R' R'').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R R'' := Algebra.Etale.comp R R' R''
  refine ⟨R'', inferInstance, inferInstance, inferInstance, Q', hQ', ?_, ((T R').2 R'').2 h1 h2⟩
  change Q'.comap ((algebraMap R' R'').comp (algebraMap R R')) = 𝔮
  rw [← Ideal.comap_comap, hQ'c, hQc]

/-- Killing along a map equal to a given one after an identification of the sources. -/
private lemma pullTop_eq_zero_of_eqToHom {Y Y' Z : TopCat.{0}} (e : Y = Y') {g : Y ⟶ Z} {g' : Y' ⟶ Z}
    (h : g = eqToHom e ≫ g') {G : OSh Z} {n : ℕ} (x : Ext.{0} (topFree Z) G n) (hx : pullTop g' x = 0) :
    pullTop g x = 0 := by
  subst e
  rw [h, eqToHom_refl, Category.id_comp]
  exact hx

/-- Transport of a class along an isomorphism of coefficients, with the transfer of killing. -/
private lemma exists_iso_class {Y Z : TopCat.{0}} (q : Y ⟶ Z) {F F' : OSh Z} (e : F ≅ F') {n : ℕ}
    (z : Ext.{0} (topFree Y) ((oPull q).obj F') n) :
    ∃ y : Ext.{0} (topFree Y) ((oPull q).obj F) n,
      ∀ {V : TopCat.{0}} (h : V ⟶ Y), pullTop h y = 0 → pullTop h z = 0 := by
  refine ⟨z.comp (Ext.mk₀ ((oPull q).map e.inv)) (add_zero n), fun {V} h hk => ?_⟩
  rw [pullTop_comp_mk₀] at hk
  exact eq_zero_of_comp_mk₀_iso' ((oPull h).mapIso ((oPull q).mapIso e.symm)) _ hk

/-- Transport of a class along a factorization of the structure map, with the transfer of killing. -/
private lemma exists_tower_class {X Y Z : TopCat.{0}} {p : Y ⟶ X} {q : X ⟶ Z} {r : Y ⟶ Z} (hpt : r = p ≫ q)
    (F : OSh Z) {n : ℕ} (z : Ext.{0} (topFree X) ((oPull q).obj F) n) :
    ∃ y : Ext.{0} (topFree Y) ((oPull r).obj F) n,
      ∀ {V : TopCat.{0}} (h : V ⟶ Y), pullTop h y = 0 → pullTop (h ≫ p) z = 0 := by
  subst hpt
  refine ⟨(pullTop p z).comp (Ext.mk₀ ((pullCompIso p q).app F).symm.hom) (add_zero n), fun {V} h hk => ?_⟩
  rw [pullTop_comp_mk₀] at hk
  rw [← pullTop_comp_eq_zero_iff]
  exact eq_zero_of_comp_mk₀_iso' ((oPull h).mapIso ((pullCompIso p q).app F).symm) _ hk

variable {m : ℕ}

/-- **Base-étale-local killing on every étale neighbourhood of `ℂ^m`.** -/
def EtKill (F : OSh (TopCat.of (Fin m → ℂ))) (n : ℕ) : Prop :=
  ∀ (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'],
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj F) n)
      (𝔮 : Ideal R') [𝔮.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0)

attribute [local irreducible] CategoryTheory.Abelian.Ext.instAddCommGroup in
/-- `EtKill` with the type of the class written as an instance of the `Ext` group over an arbitrary space, so that
it carries the instances of the lemmas on `pullTop`. -/
private lemma etKill_iff {F : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} :
    EtKill F n ↔
      ∀ (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R']
        [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'],
        letI : Algebra ℂ R' :=
          ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
        haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        ∀ (z : (fun (Y : TopCat.{0}) (G : OSh Y) => Ext.{0} (topFree Y) G n) (TopCat.of (AffPt R'))
            ((oPull (etPt (m := m) (R' := R'))).obj F))
          (𝔮 : Ideal R') [𝔮.IsPrime],
          ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
            (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
            (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
            haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
            pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) :=
  Iff.rfl

attribute [local irreducible] CategoryTheory.Abelian.Ext.instAddCommGroup in
/-- Elimination form of `EtKill`, for any compatible `ℂ`-algebra structure on the étale neighbourhood. -/
private lemma etKill_elim {F : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} (h : EtKill F n) (R' : Type) [CommRing R']
    [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'] [Algebra ℂ R']
    [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R']
    (z : (fun (Y : TopCat.{0}) (G : OSh Y) => Ext.{0} (topFree Y) G n) (TopCat.of (AffPt R'))
      ((oPull (etPt (m := m) (R' := R'))).obj F))
    (𝔮 : Ideal R') [𝔮.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
      (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
      (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) := by
  obtain rfl : ‹Algebra ℂ R'› =
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin m) ℂ) R' r
  exact etKill_iff.mp h R' z 𝔮

/-- **`EtKill` for finite pushforwards of `𝔽_p`.** -/
theorem etKill_push {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1)) (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra (MvPolynomial (Fin m) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) A] [Algebra.FiniteType ℂ A]
    [Module.Finite (MvPolynomial (Fin m) ℂ) A] (n : ℕ) :
    EtKill ((oPush (coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A))).obj (kX (ZMod p) A)) (n + 1) := by
  refine etKill_iff.mpr fun R' _ _ _ z 𝔮 _ => ?_
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (MvPolynomial (Fin m) ℂ) R' := inferInstance
  have : Algebra.FiniteType ℂ R' := Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance
  exact pulledStageKill_ihk (A := A) (R' := R') hIH z 𝔮

/-- **`EtKill` is invariant under isomorphism.** -/
theorem etKill_of_iso {F F' : OSh (TopCat.of (Fin m → ℂ))} (e : F ≅ F') {n : ℕ} (h : EtKill F n) :
    EtKill F' n := by
  refine etKill_iff.mpr fun R' _ _ _ z 𝔮 _ => ?_
  obtain ⟨y, hy⟩ := exists_iso_class _ e z
  refine exists_etale_imp (fun R'' => ⟨_, _, fun hk => ?_⟩) (etKill_iff.mp h R' y 𝔮)
  exact hy _ hk

section tower

variable {R' R'' : Type} [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra ℂ R']
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'] [CommRing R''] [Algebra R' R''] [Algebra ℂ R'']
  [IsScalarTower ℂ R' R'']

/-- The composite `ℂ[x]`-algebra structure on the top of a tower. -/
abbrev towerAlg : Algebra (MvPolynomial (Fin m) ℂ) R'' :=
  ((algebraMap R' R'').comp (algebraMap (MvPolynomial (Fin m) ℂ) R')).toAlgebra

/-- **The point maps of a tower compose.** -/
lemma etPt_tower :
    letI := towerAlg (m := m) (R' := R') (R'' := R'')
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'' := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap ℂ R'' r = algebraMap R' R'' (algebraMap (MvPolynomial (Fin m) ℂ) R'
        (algebraMap ℂ (MvPolynomial (Fin m) ℂ) r))
      rw [IsScalarTower.algebraMap_apply ℂ R' R'', IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin m) ℂ) R']
    etPt (m := m) (R' := R'') = ptHom (IsScalarTower.toAlgHom ℂ R' R'') ≫ etPt (m := m) (R' := R') := by
  ext χ i
  rfl

end tower

/-- `etPt_tower` for the `ℂ`-algebra structures of the statement of `EtKill`. -/
private lemma etPt_tower_aux (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] (R'' : Type)
    [CommRing R''] [Algebra R' R''] :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
    haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI := towerAlg (m := m) (R' := R') (R'' := R'')
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    etPt (m := m) (R' := R'') = ptHom (IsScalarTower.toAlgHom ℂ R' R'') ≫ etPt (m := m) (R' := R') := by
  ext χ i
  rfl

/-- `etKill_tower` with the type of the class written as in `etKill_iff`. -/
private lemma etKill_tower_aux {F : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} (h : EtKill F n) (R' : Type)
    [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'] (R'' : Type)
    [CommRing R''] [Algebra R' R''] [Algebra.Etale R' R''] :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
    haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (z : (fun (Y : TopCat.{0}) (G : OSh Y) => Ext.{0} (topFree Y) G n) (TopCat.of (AffPt R'))
        ((oPull (etPt (m := m) (R' := R'))).obj F))
      (𝔮 : Ideal R'') [𝔮.IsPrime],
      ∃ (R''' : Type) (_ : CommRing R''') (_ : Algebra R'' R''') (_ : Algebra.Etale R'' R''') (Q : Ideal R''')
        (_ : Q.IsPrime), Q.comap (algebraMap R'' R''') = 𝔮 ∧
        (letI : Algebra ℂ R''' := ((algebraMap R'' R''').comp (algebraMap ℂ R'')).toAlgebra
        haveI : IsScalarTower ℂ R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R'' R''') ≫ ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) := by
  intro z 𝔮 _
  obtain ⟨y, hy⟩ := exists_tower_class (etPt_tower_aux (m := m) R' R'') F z
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  let _ : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
  let _ := towerAlg (m := m) (R' := R') (R'' := R'')
  have : IsScalarTower (MvPolynomial (Fin m) ℂ) R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale (MvPolynomial (Fin m) ℂ) R'' := Algebra.Etale.comp (MvPolynomial (Fin m) ℂ) R' R''
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine exists_etale_imp (fun R''' => ⟨_, _, fun hk => ?_⟩) (etKill_elim h R'' y 𝔮)
  exact hy _ hk

/-- **`EtKill` applies on every further étale step.** -/
theorem etKill_tower {F : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} (h : EtKill F n) (R' : Type) [CommRing R']
    [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'] (R'' : Type) [CommRing R'']
    [Algebra R' R''] [Algebra.Etale R' R''] :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
    haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj F) n)
      (𝔮 : Ideal R'') [𝔮.IsPrime],
      ∃ (R''' : Type) (_ : CommRing R''') (_ : Algebra R'' R''') (_ : Algebra.Etale R'' R''') (Q : Ideal R''')
        (_ : Q.IsPrime), Q.comap (algebraMap R'' R''') = 𝔮 ∧
        (letI : Algebra ℂ R''' := ((algebraMap R'' R''').comp (algebraMap ℂ R'')).toAlgebra
        haveI : IsScalarTower ℂ R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R'' R''') ≫ ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) := by
  intro z 𝔮 _
  exact etKill_tower_aux h R' R'' z 𝔮

/-- `pullTop` is additive. -/
lemma pullTop_add {Y Y' : TopCat.{0}} (g : Y' ⟶ Y) {G : OSh Y} {n : ℕ} (x y : Ext.{0} (topFree Y) G n) :
    pullTop g (x + y) = pullTop g x + pullTop g y := by
  have key : (Ext.mk₀ (freePullIso g).hom).comp (pullTop g (x + y)) (zero_add n) =
      (Ext.mk₀ (freePullIso g).hom).comp (pullTop g x + pullTop g y) (zero_add n) := by
    rw [Ext.comp_add, ← mapExactFunctor_eq_of_pullTop, ← mapExactFunctor_eq_of_pullTop,
      ← mapExactFunctor_eq_of_pullTop, Ext.mapExactFunctor_add]
  have h := congrArg (fun u => (Ext.mk₀ (freePullIso g).inv).comp u (zero_add n)) key
  simpa only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp] using h

/-- The two components of a class with coefficients in a biproduct, with the transfer of killing. -/
private lemma exists_biprod_classes {Y Z : TopCat.{0}} (q : Y ⟶ Z) {A B S : OSh Z} (fst : S ⟶ A) (snd : S ⟶ B)
    (inl : A ⟶ S) (inr : B ⟶ S) (total : fst ≫ inl + snd ≫ inr = 𝟙 S) {n : ℕ}
    (z : Ext.{0} (topFree Y) ((oPull q).obj S) n) :
    ∃ (y₁ : Ext.{0} (topFree Y) ((oPull q).obj A) n) (y₂ : Ext.{0} (topFree Y) ((oPull q).obj B) n),
      ∀ {W V : TopCat.{0}} (g : W ⟶ Y) (k : V ⟶ W), pullTop g y₁ = 0 → pullTop (k ≫ g) y₂ = 0 →
        pullTop (k ≫ g) z = 0 := by
  refine ⟨z.comp (Ext.mk₀ ((oPull q).map fst)) (add_zero n), z.comp (Ext.mk₀ ((oPull q).map snd)) (add_zero n),
    fun {W V} g k h1 h2 => ?_⟩
  have h1' := pullTop_eq_zero_of_factor k rfl _ h1
  have hz : z =
      (z.comp (Ext.mk₀ ((oPull q).map fst)) (add_zero n)).comp (Ext.mk₀ ((oPull q).map inl)) (add_zero n) +
      (z.comp (Ext.mk₀ ((oPull q).map snd)) (add_zero n)).comp (Ext.mk₀ ((oPull q).map inr)) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      ← Functor.map_comp, ← Functor.map_comp, ← Ext.comp_add, ← Ext.mk₀_add, ← Functor.map_add, total,
      CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]
  rw [hz, pullTop_add, pullTop_comp_mk₀ _ _ (z.comp (Ext.mk₀ ((oPull q).map fst)) (add_zero n)),
    pullTop_comp_mk₀ _ _ (z.comp (Ext.mk₀ ((oPull q).map snd)) (add_zero n)), h1', h2, Ext.zero_comp, Ext.zero_comp,
    add_zero]

/-- **`EtKill` is closed under binary biproducts.** -/
theorem etKill_biprod {A B : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} (hA : EtKill A n) (hB : EtKill B n) :
    EtKill (A ⊞ B) n := by
  refine etKill_iff.mpr fun R' _ _ _ z 𝔮 _ => ?_
  obtain ⟨y₁, y₂, hy⟩ := exists_biprod_classes _ (biprod.fst (X := A) (Y := B)) biprod.snd biprod.inl biprod.inr
    biprod.total z
  refine exists_etale_trans (fun R'' => ⟨_, fun R''' => ⟨_, fun hk1 hk2 => ?_⟩⟩) (etKill_iff.mp hA R' y₁ 𝔮)
    (fun R'' _ _ _ Q _ => etKill_tower_aux hB R' R'' y₂ Q)
  refine pullTop_eq_zero_of_eqToHom ?_ ?_ z (hy _ _ hk1 hk2)
  · rfl
  · rfl

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
