/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ZeroLocusQuotient
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.DirectImage.IsZeroOfVanishingStalks
import StableAdams.RingTheory.Etale.Lift.Quotient
import StableAdams.Topology.Sheaves.Leray.R1ComponentVanishing
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale-local killing on the quotient algebras `R' ⧸ (δ)`

* `ext_eq_zero_of_isEmpty`, `isEmpty_affPt_quot_unit`: classes on an empty space vanish; the points of a quotient by a
  unit are empty.
* **`QuotKillE δ G n`**: for every étale neighbourhood `R'` of `ℂ^m`, every class with coefficients `qMap^* G` on
  `AffPt(R' ⧸ (δ))` dies along an étale `R' ⧸ (δ) → E` with a prime over any given prime of `R' ⧸ (δ)`.
* **`quotKill_of_quotKillE`**: `QuotKillE` gives `QuotKill`. For a prime `𝔮 ∋ δ` of `R'`, apply `QuotKillE` at
  `𝔮 ⧸ (δ)` and lift the étale `E` with `exists_etale_lift_quotient` to an étale `R' → R''` with
  `E → R'' ⧸ (δ)`; the prime of `R''` lies over `𝔮` and the point map of `R'' ⧸ (δ)` factors through `AffPt E`.
  For `δ ∉ 𝔮`, `R'' = R'_δ` has empty stratum.
* **`frameLocSys_etKill_of_quotKillE`**: for a `FrameLocSys` `R`, `EtKill R (n + 1)` follows from `QuotKillE` of
  `i^* R`.

So the stratum input is étale-local on the hypersurface algebras themselves, the form produced
by the base-dimension induction.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- Classes on an empty space vanish. -/
lemma ext_eq_zero_of_isEmpty {Z : TopCat.{0}} [IsEmpty Z] (G : OSh Z) {n : ℕ}
    (x : Ext.{0} (topFree Z) G n) : x = 0 :=
  ext_eq_zero_of_isZero (isZero_of_sections_zero fun W r =>
    section_zero_of_locally_zero G W r fun y _ => isEmptyElim y) x

/-- The points of a quotient by a unit are empty. -/
lemma isEmpty_affPt_quot_unit {T : Type} [CommRing T] [Algebra ℂ T] {u : T} (hu : IsUnit u) :
    IsEmpty (AffPt (T ⧸ Ideal.span {u})) := by
  refine ⟨fun χ => ?_⟩
  have h1 : χ 1 = 1 := map_one χ
  have h0 : (1 : T ⧸ Ideal.span {u}) = 0 := by
    rw [Ideal.span_singleton_eq_top.2 hu] at *
    exact Ideal.Quotient.eq_zero_iff_mem.2 Submodule.mem_top
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ)

/-- **Étale-local killing on the quotient algebras themselves.** For every étale neighbourhood `R'` of `ℂ^m`, every
class with coefficients `qMap^* G` on `AffPt(R' ⧸ (δ))` dies along an étale `R' ⧸ (δ) → E` with a prime over any
given prime. -/
def QuotKillE (G : OSh (TopCat.of (zSet δ))) (n : ℕ) : Prop :=
  ∀ (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'],
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (y : Ext.{0} (topFree (TopCat.of (AffPt (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}))))
        ((oPull (qMap δ R')).obj G) n)
      (𝔮 : Ideal (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ})) [𝔮.IsPrime],
      ∃ (E : Type) (_ : CommRing E) (_ : Algebra (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) E)
        (_ : Algebra.Etale (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) E) (Q : Ideal E)
        (_ : Q.IsPrime), Q.comap (algebraMap _ E) = 𝔮 ∧
        (letI : Algebra ℂ E := ((algebraMap _ E).comp
          (algebraMap ℂ (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}))).toAlgebra
        haveI : IsScalarTower ℂ (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) E :=
          IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}) E)) y
          = 0)

/-- The ring-level step from étale algebras over `R' ⧸ (t)` to étale algebras over `R'`: a statement `P₁` about
étale `R' ⧸ (t)`-algebras `E` gives a statement `P₂` about étale `R'`-algebras `R''` once `P₁ E` implies `P₂ R''`
whenever the point map of `R'' ⧸ (t)` factors through `AffPt E`, and `P₂ R''` holds when `R'' ⧸ (t)` has no points. -/
private lemma exists_etale_of_quot {R' : Type} [CommRing R'] [iC : Algebra ℂ R'] (t : R') (𝔮 : Ideal R')
    [𝔮.IsPrime] {P₁ : ∀ (E : Type) (_ : CommRing E) (_ : Algebra (R' ⧸ Ideal.span {t}) E), Prop}
    {P₂ : ∀ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R''), Prop}
    (hP : ∀ (E : Type) [i1 : CommRing E] [i2 : Algebra (R' ⧸ Ideal.span {t}) E] (R'' : Type) [j1 : CommRing R'']
      [j2 : Algebra R' R''],
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      letI : Algebra ℂ E := ((algebraMap _ E).comp (algebraMap ℂ (R' ⧸ Ideal.span {t}))).toAlgebra
      haveI : IsScalarTower ℂ (R' ⧸ Ideal.span {t}) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ∀ k : TopCat.of (AffPt (R'' ⧸ Ideal.span {algebraMap R' R'' t})) ⟶ TopCat.of (AffPt E),
        k ≫ ptHom (IsScalarTower.toAlgHom ℂ (R' ⧸ Ideal.span {t}) E) =
          ptHom (Ideal.quotientMapₐ (Ideal.span {algebraMap R' R'' t}) (IsScalarTower.toAlgHom ℂ R' R'')
            (dIdeal_le t)) →
        P₁ E i1 i2 → P₂ R'' j1 j2)
    (h0 : ∀ (R'' : Type) [j1 : CommRing R''] [j2 : Algebra R' R''],
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      ∀ [IsEmpty (AffPt (R'' ⧸ Ideal.span {algebraMap R' R'' t}))], P₂ R'' j1 j2)
    (h : ∀ [(𝔮.map (Ideal.Quotient.mk (Ideal.span {t}))).IsPrime],
      ∃ (E : Type) (i1 : CommRing E) (i2 : Algebra (R' ⧸ Ideal.span {t}) E)
        (_ : Algebra.Etale (R' ⧸ Ideal.span {t}) E) (Q : Ideal E) (_ : Q.IsPrime),
        Q.comap (algebraMap _ E) = 𝔮.map (Ideal.Quotient.mk (Ideal.span {t})) ∧ P₁ E i1 i2) :
    ∃ (R'' : Type) (j1 : CommRing R'') (j2 : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
      (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧ P₂ R'' j1 j2 := by
  by_cases htq : t ∈ 𝔮
  · let I := Ideal.span {t}
    let mkI := Ideal.Quotient.mk I
    have hI : I ≤ 𝔮 := (Ideal.span_singleton_le_iff_mem _).2 htq
    have hker : RingHom.ker mkI ≤ 𝔮 := by
      rw [Ideal.mk_ker]
      exact hI
    let qb := 𝔮.map mkI
    have hqb : qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hqbc : qb.comap mkI = 𝔮 := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.2 hker
    obtain ⟨E, i1, i2, i3, 𝔔, h𝔔, h𝔔c, hk⟩ := @h hqb
    replace h𝔔c : 𝔔.comap (algebraMap (R' ⧸ I) E) = qb := h𝔔c
    obtain ⟨R'', j1, j2, j3, ψ, Q'', hQ'', hIQ, hcomap, hcompat⟩ := exists_etale_lift_quotient I 𝔔
    let J := I.map (algebraMap R' R'')
    let mkJ := Ideal.Quotient.mk J
    have hJ : J = Ideal.span {algebraMap R' R'' t} := by
      change Ideal.map _ (Ideal.span {t}) = _
      rw [Ideal.map_span, Set.image_singleton]
    have hQJ : (Q''.map mkJ).comap mkJ = Q'' := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker]
      exact sup_eq_left.2 hIQ
    refine ⟨R'', j1, j2, j3, Q'', hQ'', ?_, ?_⟩
    · ext r
      rw [Ideal.mem_comap, ← hQJ, Ideal.mem_comap, ← hqbc, Ideal.mem_comap]
      rw [← hcompat r, ← h𝔔c, Ideal.mem_comap, ← hcomap, Ideal.mem_comap]
    · let _ : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      have : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let _ : Algebra ℂ E := ((algebraMap (R' ⧸ I) E).comp (algebraMap ℂ (R' ⧸ I))).toAlgebra
      have : IsScalarTower ℂ (R' ⧸ I) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let e := Ideal.quotEquivOfEq hJ
      have he : ∀ r : R'', e (mkJ r) = Ideal.Quotient.mk _ r := fun r => Ideal.quotEquivOfEq_mk hJ r
      have hψ : ∀ r : R', e (ψ (algebraMap (R' ⧸ I) E (mkI r))) =
          Ideal.Quotient.mk (Ideal.span {algebraMap R' R'' t}) (algebraMap R' R'' r) := fun r => by
        rw [hcompat r, he]
      let ψ' : E →ₐ[ℂ] R'' ⧸ Ideal.span {algebraMap R' R'' t} :=
        { e.toRingHom.comp ψ with
          commutes' := fun c => by
            change e (ψ (algebraMap (R' ⧸ I) E (mkI (algebraMap ℂ R' c)))) = _
            rw [hψ]
            rfl }
      have hfac : ptHom ψ' ≫ ptHom (IsScalarTower.toAlgHom ℂ (R' ⧸ I) E) =
          ptHom (Ideal.quotientMapₐ (Ideal.span {algebraMap R' R'' t}) (IsScalarTower.toAlgHom ℂ R' R'')
            (dIdeal_le t)) := by
        ext χ a
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        change χ (e (ψ (algebraMap (R' ⧸ I) E (mkI r)))) = χ (Ideal.Quotient.mk _ (algebraMap R' R'' r))
        rw [hψ]
      exact hP E R'' (ptHom ψ') hfac hk
  · -- off the stratum: invert `t`
    let R'' := Localization.Away t
    have hdisj : Disjoint (Submonoid.powers t : Set R') 𝔮 :=
      (Ideal.disjoint_powers_iff_notMem t (Ideal.IsPrime.isRadical ‹_›)).2 htq
    have hQ := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) R'' 𝔮 ‹_› hdisj
    have hQc := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) R'' ‹_› hdisj
    refine ⟨R'', inferInstance, inferInstance, inferInstance, 𝔮.map (algebraMap R' R''), hQ, hQc, ?_⟩
    let _ : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
    have : IsEmpty (AffPt (R'' ⧸ Ideal.span {algebraMap R' R'' t})) :=
      isEmpty_affPt_quot_unit (IsLocalization.Away.algebraMap_isUnit t)
    exact @h0 R'' _ _ this

attribute [local irreducible] CategoryTheory.Abelian.Ext.instAddCommGroup in
/-- **`QuotKillE` gives `QuotKill`** (L1 lifts the étale quotient algebras to étale neighbourhoods of `ℂ^m`). -/
theorem quotKill_of_quotKillE (G : OSh (TopCat.of (zSet δ))) {n : ℕ} (h : QuotKillE δ G n) : QuotKill δ G n := by
  intro R' _ _ _ y 𝔮 _
  -- typed before it meets the goal, so that the two forms of the `Ext` groups are compared once
  have key := exists_etale_of_quot
    (iC := ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra)
    (algebraMap (MvPolynomial (Fin m) ℂ) R' δ) 𝔮 (fun E _ _ R'' _ _ k hk => pullTop_eq_zero_of_factor k hk y)
    (fun R'' _ _ _ => ext_eq_zero_of_isEmpty _ (pullTop _ y)) (h R' y _)
  exact key

/-- **BaseKill reduced to étale-local killing on `R' ⧸ (δ)`** for a `FrameLocSys` `R`. -/
theorem frameLocSys_etKill_of_quotKillE (p : ℕ) [Fact p.Prime] (hIH : IHk p (m + 1)) (hδ : δ ≠ 0)
    (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) (n : ℕ)
    (hZ : QuotKillE δ ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (zSet δ))).obj R) (n + 1)) :
    EtKill R (n + 1) :=
  frameLocSys_etKill_of_quotKill δ p hIH hδ R hR n (quotKill_of_quotKillE δ _ hZ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
