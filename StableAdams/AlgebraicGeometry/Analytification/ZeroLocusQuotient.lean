/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.StratumDevissage
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
public import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
public import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stratum `{δ = 0}` of an étale neighbourhood is `AffPt(R' ⧸ (δ))`

* `range_comap_span`, **`zeroHomeo`**: `AffPt(T ⧸ (t)) ≃ₜ {χ | χ t = 0}` for any `ℂ`-algebra `T`.
* `zSet`, `etPt_eval`, **`etPt_preimage_zSet`**: for an étale neighbourhood `R'` of `ℂ^m`, the preimage of
  `{δ = 0}` is `{χ | χ δ = 0}`.
* `qMap_mem`, **`qMap`**: `AffPt(R' ⧸ (δ)) → {δ = 0}`.
* `dIdeal_le`, **`QuotKill δ G n`**: classes with coefficients `qMap^* G` on `AffPt(R' ⧸ (δ))` die along
  `AffPt(R'' ⧸ (δ)) → AffPt(R' ⧸ (δ))` for a further étale `R' → R''` with a prime over any prime of `R'`.
* **`stratKill_of_quotKill`**: `QuotKill δ G n` gives `StratKill {δ = 0} G n`: pull the class to
  `AffPt(R' ⧸ (δ))` through `zeroHomeo`, kill it there, and factor the restriction to `etPt⁻¹{δ = 0}` in `R''`
  through the inverse chart (`pullTop_eq_zero_of_factor`).
* **`frameLocSys_etKill_of_quotKill`**: for a `FrameLocSys` `R`, `EtKill R (n + 1)` follows from `QuotKill` of
  `i^* R` (with `frameLocSys_etKill_of_stratKill`).

This is the ring-level form of the stratum input: the refinements act on the étale
algebras `R' ⧸ (δ)` directly.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section zero

variable (T : Type) [CommRing T] [Algebra ℂ T] (t : T)

/-- The image of `AffPt(T ⧸ (t))` in `AffPt T` is the zero set of `t`. -/
theorem range_comap_span (t : T) :
    Set.range (AffPt.comap (Ideal.Quotient.mkₐ ℂ (Ideal.span {t}))) = {χ : AffPt T | χ t = 0} := by
  rw [(AffPt.isClosedEmbedding_comap _ Ideal.Quotient.mk_surjective).2]
  ext χ
  constructor
  · intro h
    apply h
    change Ideal.Quotient.mk _ _ = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  · intro h a ha
    have ha' : a ∈ Ideal.span {t} := Ideal.Quotient.eq_zero_iff_mem.1 ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    change χ (c * t) = 0
    rw [map_mul, show χ t = 0 from h, mul_zero]

/-- **`AffPt(T ⧸ (t)) ≃ₜ {χ | χ t = 0}`.** -/
def zeroHomeo : AffPt (T ⧸ Ideal.span {t}) ≃ₜ {χ : AffPt T | χ t = 0} :=
  ((AffPt.isClosedEmbedding_comap _ Ideal.Quotient.mk_surjective).1.isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (range_comap_span T t))

/-- `zeroHomeo` is restriction along the quotient map. -/
lemma zeroHomeo_val (χ : AffPt (T ⧸ Ideal.span {t})) :
    (zeroHomeo T t χ : AffPt T) = AffPt.comap (Ideal.Quotient.mkₐ ℂ (Ideal.span {t})) χ := rfl

end zero

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ)

/-- The zero set `{δ = 0}`. -/
abbrev zSet : Set (Fin m → ℂ) := (complOpen δ : Set (Fin m → ℂ))ᶜ

section pre

variable (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra ℂ R']
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R']

/-- Evaluation of `δ` at the image point. -/
lemma etPt_eval (χ : AffPt R') : MvPolynomial.eval (etPt (m := m) (R' := R') χ) δ =
    χ (algebraMap (MvPolynomial (Fin m) ℂ) R' δ) := by
  rw [show χ (algebraMap (MvPolynomial (Fin m) ℂ) R' δ) =
    χ (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) R' δ) from rfl, AffPt.apply_q_eq_eval]
  rfl

/-- **The preimage of `{δ = 0}` is the zero set of `δ`.** -/
lemma etPt_preimage_zSet : (etPt (m := m) (R' := R')) ⁻¹' zSet δ =
    {χ : AffPt R' | χ (algebraMap (MvPolynomial (Fin m) ℂ) R' δ) = 0} := by
  ext χ
  simp only [Set.mem_preimage, Set.mem_compl_iff]
  change ¬ (MvPolynomial.eval (etPt (m := m) (R' := R') χ) δ ≠ 0) ↔ _
  rw [not_not, etPt_eval]
  rfl

/-- Points of `R' ⧸ (δ)` map to `{δ = 0}`. -/
lemma qMap_mem (χ : AffPt (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ})) :
    etPt (m := m) (R' := R') (AffPt.comap (Ideal.Quotient.mkₐ ℂ _) χ) ∈ zSet δ := by
  have h : (zeroHomeo R' (algebraMap (MvPolynomial (Fin m) ℂ) R' δ) χ : AffPt R') ∈
      (etPt (m := m) (R' := R')) ⁻¹' zSet δ := by
    rw [etPt_preimage_zSet]
    exact (zeroHomeo R' (algebraMap (MvPolynomial (Fin m) ℂ) R' δ) χ).2
  exact h

/-- The points of `R' ⧸ (δ)` mapping to `{δ = 0}`. -/
def qMap : TopCat.of (AffPt (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ})) ⟶ TopCat.of (zSet δ) :=
  TopCat.ofHom ⟨fun χ => ⟨etPt (m := m) (R' := R') (AffPt.comap (Ideal.Quotient.mkₐ ℂ _) χ), qMap_mem δ R' χ⟩,
    ((etPt (m := m) (R' := R')).hom.continuous.comp (AffPt.continuous_comap _)).subtype_mk _⟩

end pre

/-- `(t) ⊆ ((t))` along `R' → R''`. -/
lemma dIdeal_le {R' R'' : Type} [CommRing R'] [CommRing R''] [Algebra ℂ R'] [Algebra ℂ R''] [Algebra R' R'']
    [IsScalarTower ℂ R' R''] (t : R') :
    Ideal.span {t} ≤ (Ideal.span {algebraMap R' R'' t}).comap (IsScalarTower.toAlgHom ℂ R' R'') := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- **Étale-local killing on `R' ⧸ (δ)`**, for étale neighbourhoods `R'` of `ℂ^m`. -/
def QuotKill (G : OSh (TopCat.of (zSet δ))) (n : ℕ) : Prop :=
  ∀ (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'],
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (y : Ext.{0} (topFree (TopCat.of (AffPt (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ}))))
        ((oPull (qMap δ R')).obj G) n) (𝔮 : Ideal R') [𝔮.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (Ideal.quotientMapₐ (Ideal.span {algebraMap R' R'' (algebraMap (MvPolynomial (Fin m) ℂ) R' δ)})
          (IsScalarTower.toAlgHom ℂ R' R'') (dIdeal_le _))) y = 0)

/-- Monotonicity of the étale-refinement existential in its last component. -/
private lemma exists_etale_imp {R' : Type} [CommRing R'] (𝔮 : Ideal R')
    {P₁ P₂ : ∀ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R''), Prop}
    (hP : ∀ (R'' : Type) [i1 : CommRing R''] [i2 : Algebra R' R''] [Algebra.Etale R' R''],
      P₁ R'' i1 i2 → P₂ R'' i1 i2)
    (h : ∃ (R'' : Type) (i1 : CommRing R'') (i2 : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
      (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧ P₁ R'' i1 i2) :
    ∃ (R'' : Type) (i1 : CommRing R'') (i2 : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
      (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧ P₂ R'' i1 i2 := by
  obtain ⟨R'', i1, i2, i3, Q, hQ, hQc, hk⟩ := h
  exact ⟨R'', i1, i2, i3, Q, hQ, hQc, hP R'' hk⟩

/-- The class on a chart `ι : X ⟶ P` attached to a class on `P`, with its killing property. -/
private lemma exists_chartClass {X P Z : TopCat.{0}} (ι : X ⟶ P) (pm : P ⟶ Z) (q : X ⟶ Z) (hιq : ι ≫ pm = q)
    (G : OSh Z) {n : ℕ} (y : Ext.{0} (topFree P) ((oPull pm).obj G) n) :
    ∃ z : Ext.{0} (topFree X) ((oPull q).obj G) n, ∀ {X'' P'' : TopCat.{0}} (a : X'' ⟶ X) (k : P'' ⟶ X'')
      (g' : P'' ⟶ P), k ≫ a ≫ ι = g' → pullTop a z = 0 → pullTop g' y = 0 := by
  subst hιq
  refine ⟨(pullTop ι y).comp (Ext.mk₀ ((pullCompIso ι pm).app G).inv) (add_zero n), fun a k g' hfac hk => ?_⟩
  rw [pullTop_comp_mk₀] at hk
  have hk' : pullTop a (pullTop ι y) = 0 :=
    eq_zero_of_comp_mk₀_iso' ((oPull a).mapIso ((pullCompIso ι pm).app G).symm) _ hk
  exact pullTop_eq_zero_of_factor k hfac y ((pullTop_comp_eq_zero_iff _ _ y).1 hk')

/-- The chart `AffPt(R' ⧸ (δ)) ⟶ etPt⁻¹{δ = 0}` and, over every `R' → R''`, the inverse chart. -/
private lemma exists_chart (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∃ ι : TopCat.of (AffPt (R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin m) ℂ) R' δ})) ⟶
        TopCat.of ((etPt (m := m) (R' := R')) ⁻¹' zSet δ : Set (AffPt R')),
      ι ≫ preMap (X := TopCat.of (Fin m → ℂ)) (zSet δ) (etPt (m := m) (R' := R')) = qMap δ R' ∧
      ∀ (R'' : Type) [CommRing R''] [Algebra R' R''],
        letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        ∃ k : TopCat.of ((ptHom (IsScalarTower.toAlgHom ℂ R' R'')) ⁻¹' ((etPt (m := m) (R' := R')) ⁻¹' zSet δ) :
            Set (AffPt R'')) ⟶
            TopCat.of (AffPt (R'' ⧸ Ideal.span {algebraMap R' R'' (algebraMap (MvPolynomial (Fin m) ℂ) R' δ)})),
          k ≫ ptHom (Ideal.quotientMapₐ (Ideal.span {algebraMap R' R'' (algebraMap (MvPolynomial (Fin m) ℂ) R' δ)})
            (IsScalarTower.toAlgHom ℂ R' R'') (dIdeal_le _)) ≫ ι =
            preMap (X := TopCat.of (AffPt R')) ((etPt (m := m) (R' := R')) ⁻¹' zSet δ)
              (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) := by
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t := algebraMap (MvPolynomial (Fin m) ℂ) R' δ
  let e' := etPt (m := m) (R' := R')
  have hset : {χ : AffPt R' | χ t = 0} = e' ⁻¹' zSet δ := (etPt_preimage_zSet δ R').symm
  let H : AffPt (R' ⧸ Ideal.span {t}) ≃ₜ (e' ⁻¹' zSet δ : Set (AffPt R')) :=
    (zeroHomeo R' t).trans (Homeomorph.setCongr hset)
  let ι : TopCat.of (AffPt (R' ⧸ Ideal.span {t})) ⟶ TopCat.of (e' ⁻¹' zSet δ : Set (AffPt R')) :=
    TopCat.ofHom ⟨H, H.continuous⟩
  refine ⟨ι, ?_, fun R'' _ _ => ?_⟩
  · ext χ
    rfl
  let _ : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
  have : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let qA := Ideal.quotientMapₐ (Ideal.span {algebraMap R' R'' t}) (IsScalarTower.toAlgHom ℂ R' R'') (dIdeal_le t)
  -- the inverse chart on `R''`
  let h₂ := ptHom (IsScalarTower.toAlgHom ℂ R' R'')
  let t'' := algebraMap R' R'' t
  have hset'' : {χ : AffPt R'' | χ t'' = 0} = h₂ ⁻¹' (e' ⁻¹' zSet δ) := by
    rw [← hset]
    rfl
  let H'' : AffPt (R'' ⧸ Ideal.span {t''}) ≃ₜ (h₂ ⁻¹' (e' ⁻¹' zSet δ) : Set (AffPt R'')) :=
    (zeroHomeo R'' t'').trans (Homeomorph.setCongr hset'')
  let k : TopCat.of (h₂ ⁻¹' (e' ⁻¹' zSet δ) : Set (AffPt R'')) ⟶ TopCat.of (AffPt (R'' ⧸ Ideal.span {t''})) :=
    TopCat.ofHom ⟨H''.symm, H''.symm.continuous⟩
  refine ⟨k, ?_⟩
  change k ≫ (ptHom qA ≫ ι) = preMap (X := TopCat.of (AffPt R')) (e' ⁻¹' zSet δ) h₂
  ext s : 1
  apply Subtype.ext
  have hw : (H'' (H''.symm s) : AffPt R'') = s.1 := congrArg Subtype.val (H''.apply_symm_apply s)
  apply AlgHom.ext
  intro a
  change (H''.symm s) (qA (Ideal.Quotient.mk _ a)) = s.1 (algebraMap R' R'' a)
  rw [← hw]
  rfl

attribute [local irreducible] CategoryTheory.Abelian.Ext.instAddCommGroup in
/-- **`QuotKill` gives `StratKill`**: classes on `etPt⁻¹{δ = 0}` are classes on `AffPt(R' ⧸ (δ))`. -/
theorem stratKill_of_quotKill (G : OSh (TopCat.of (zSet δ))) {n : ℕ} (h : QuotKill δ G n) :
    StratKill (zSet δ) G n := by
  intro R' _ _ _ y 𝔮 _
  have hc := exists_chart δ R'
  have hz := exists_chartClass hc.choose _ _ hc.choose_spec.1 G y
  have hP : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''] [Algebra.Etale R' R''], _ → _ :=
    fun R'' _ _ _ => hz.choose_spec _ _ _ (hc.choose_spec.2 R'').choose_spec
  -- typed before it meets the goal, so that the two forms of the `Ext` groups are compared once
  have key := exists_etale_imp 𝔮 hP (h R' hz.choose 𝔮)
  exact key

/-- **BaseKill reduced to the quotient form on `{δ = 0}`**: for a `FrameLocSys` `R`, `EtKill R (n + 1)` follows from
`QuotKill` of `i^* R`. -/
theorem frameLocSys_etKill_of_quotKill (p : ℕ) [Fact p.Prime] (hIH : IHk p (m + 1)) (hδ : δ ≠ 0)
    (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) (n : ℕ)
    (hZ : QuotKill δ ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (zSet δ))).obj R) (n + 1)) :
    EtKill R (n + 1) :=
  frameLocSys_etKill_of_stratKill p δ hIH hδ R hR n (stratKill_of_quotKill δ _ hZ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
