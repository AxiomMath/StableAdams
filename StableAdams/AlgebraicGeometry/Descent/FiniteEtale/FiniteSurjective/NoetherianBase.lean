module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.CompleteBase
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Coproduct
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FaithfullyFlat.Effective
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FaithfullyFlat.Equivalence
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FaithfullyFlat.LocalOnBase
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.ReducedBase
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Effective descent along finite surjective maps over a Noetherian affine base (E5)

* `toCompl`, `toCompl_surjective`, `isNoetherianRing_compl`: `A⟦X⟧ ⟶ Â`, `X ↦ r`, onto the `(r)`-adic completion,
  so `Â` is Noetherian for `A` Noetherian;
* `faithfullyFlat_prod`: `A ⟶ A_r × Â` is faithfully flat; `complQuotEquiv`: `Â ⧸ r Â ≃ A ⧸ r A`;
  `exists_free_away`: generic freeness of a finite module over a reduced Noetherian ring;
* `Good A`: effectivity for every finite map out of `A` with surjective `Spec`; `good_of_iso`, the three cases
  `good_of_subsingleton`, `good_of_nil` (E1 + R1), `good_of_reduced` (E3 over `A_r`, E4 over `Â` with the closed
  fibre by induction, gluing by `essSurj_coprodMap` and `essSurj_of_flat_cover`), and Noetherian induction
  `good_quotient`;
* **`essSurj_of_isNoetherianRing`**.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

/-! ### The completion along a principal ideal of a Noetherian ring is Noetherian -/

section completion

variable {A : Type u} [CommRing A] (r : A)

lemma X_pow_dvd_sub_trunc (n : ℕ) (q : Polynomial A) :
    (Polynomial.X ^ n : Polynomial A) ∣ q - PowerSeries.trunc n (q : PowerSeries A) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd, Polynomial.coeff_coe, sub_self]

lemma mk_eval_trunc (n : ℕ) (q : Polynomial A) :
    Ideal.Quotient.mk (Ideal.span {r} ^ n) ((PowerSeries.trunc n (q : PowerSeries A)).eval r) =
      Ideal.Quotient.mk (Ideal.span {r} ^ n) (q.eval r) := by
  obtain ⟨s, hs⟩ := X_pow_dvd_sub_trunc n q
  rw [eq_comm, Ideal.Quotient.eq, ← Polynomial.eval_sub, hs, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- Evaluation of a power series at `r` modulo `r ^ n`. -/
noncomputable def evTrunc (n : ℕ) : PowerSeries A →+* A ⧸ Ideal.span {r} ^ n where
  toFun F := Ideal.Quotient.mk _ ((PowerSeries.trunc n F).eval r)
  map_one' := by
    rw [show (1 : PowerSeries A) = ((1 : Polynomial A) : PowerSeries A) from Polynomial.coe_one.symm,
      mk_eval_trunc]
    simp
  map_mul' F G := by
    rw [← map_mul, ← Polynomial.eval_mul, ← mk_eval_trunc r n (PowerSeries.trunc n F * PowerSeries.trunc n G),
      Polynomial.coe_mul, ← PowerSeries.trunc_trunc_mul_trunc]
  map_zero' := by simp
  map_add' F G := by simp [map_add]

lemma evTrunc_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {r}) hle).comp (evTrunc r n) = evTrunc r m := by
  ext F
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (Ideal.Quotient.mk (Ideal.span {r} ^ n) _) =
    Ideal.Quotient.mk (Ideal.span {r} ^ m) _
  rw [Ideal.Quotient.factor_mk, ← mk_eval_trunc r m (PowerSeries.trunc n F),
    PowerSeries.trunc_trunc_of_le F hle]

/-- The ring map `A⟦X⟧ ⟶ Â`, `X ↦ r`, to the `(r)`-adic completion. -/
noncomputable def toCompl : PowerSeries A →+* AdicCompletion (Ideal.span {r}) A :=
  AdicCompletion.liftRingHom (Ideal.span {r}) (evTrunc r) (fun hle => evTrunc_compat r hle)

lemma exists_coeff (c : AdicCompletion.AdicCauchySequence (Ideal.span {r}) A) (n : ℕ) :
    ∃ b : A, c (n + 1) - c n = r ^ n * b := by
  have h := (c.property (Nat.le_succ n))
  rw [SModEq.sub_mem] at h
  have h' : c n - c (n + 1) ∈ Ideal.span {r} ^ n := by simpa using h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h'
  obtain ⟨b, hb⟩ := h'
  exact ⟨-b, by rw [mul_neg, ← hb]; ring⟩

lemma toCompl_surjective : Function.Surjective (toCompl r) := by
  intro x
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (Ideal.span {r}) A x
  choose b hb using exists_coeff r c
  let a : ℕ → A := fun k => b k + if k = 0 then c 0 else 0
  refine ⟨PowerSeries.mk a, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [toCompl, AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_mk]
  change Ideal.Quotient.mk _ ((PowerSeries.trunc n (PowerSeries.mk a)).eval r) = _
  rcases n with _ | n
  · exact Subsingleton.elim (h := by rw [pow_zero, Ideal.one_eq_top]; infer_instance) _ _
  congr 1
  rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [PowerSeries.coeff_mk, RingHom.id_apply, a, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ m, ∑ i ∈ Finset.range m, b i * r ^ i = c m - c 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, mul_comm (b m), ← hb m]; ring
  rw [h1, Finset.sum_range_succ']
  simp

instance isNoetherianRing_compl [IsNoetherianRing A] :
    IsNoetherianRing (AdicCompletion (Ideal.span {r}) A) :=
  isNoetherianRing_of_surjective _ _ (toCompl r) (toCompl_surjective r)

end completion

/-! ### Algebraic helpers -/

section algebra

lemma flat_prod (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  have hM := Module.Flat.iff_rTensor_injective'.1 (inferInstance : Module.Flat R M) I
  have hN := Module.Flat.iff_rTensor_injective'.1 (inferInstance : Module.Flat R N) I
  have hc : (TensorProduct.prodRight R R R M N).toLinearMap ∘ₗ LinearMap.rTensor (M × N) I.subtype =
      (LinearMap.prodMap (LinearMap.rTensor M I.subtype) (LinearMap.rTensor N I.subtype)) ∘ₗ
        (TensorProduct.prodRight R R I M N).toLinearMap := by
    apply TensorProduct.ext'
    intro i x
    rfl
  have hinj : Function.Injective ((TensorProduct.prodRight R R R M N).toLinearMap ∘ₗ
      LinearMap.rTensor (M × N) I.subtype) := by
    rw [hc]
    exact (Prod.map_injective.2 ⟨hM, hN⟩).comp (TensorProduct.prodRight R R I M N).injective
  exact Function.Injective.of_comp hinj

variable {A : Type u} [CommRing A]

lemma specMap_surjective_iff {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Surjective (Spec.map (CommRingCat.ofHom f)) ↔ Function.Surjective (PrimeSpectrum.comap f) :=
  ⟨fun h => h.surj, fun h => ⟨h⟩⟩

/-- Base change of a map with surjective `Spec` has surjective `Spec`. -/
lemma comap_surjective_tensor (R S B : Type u) [CommRing R] [CommRing S] [CommRing B] [Algebra R S]
    [Algebra R B] (h : Function.Surjective (PrimeSpectrum.comap (algebraMap R B))) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap S (S ⊗[R] B))) := by
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S B)
  have hB : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))) := (specMap_surjective_iff _).2 h
  have := MorphismProperty.of_isPullback (P := @Surjective) hp.flip hB
  exact (specMap_surjective_iff _).1 this

lemma comap_surjective_prod (r : A) :
    Function.Surjective
      (PrimeSpectrum.comap (algebraMap A (Localization.Away r × AdicCompletion (Ideal.span {r}) A))) := by
  intro P
  by_cases hr : r ∈ P.asIdeal
  · let I := Ideal.span {r}
    have hI : I ≤ P.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hr
    have hQ0 : (P.asIdeal.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI)
    let Q : Ideal (Localization.Away r × AdicCompletion I A) :=
      ((P.asIdeal.map (Ideal.Quotient.mk I)).comap (AdicCompletion.evalOneₐ I).toRingHom).comap
        (RingHom.snd _ _)
    have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
    refine ⟨⟨Q, hQ⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap _ Q = P.asIdeal
    simp only [Q, Ideal.comap_comap]
    have : ((AdicCompletion.evalOneₐ I).toRingHom.comp (RingHom.snd _ _)).comp
        (algebraMap A (Localization.Away r × AdicCompletion I A)) = Ideal.Quotient.mk I := by
      ext a; rfl
    rw [this, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hI]
  · have hd : Disjoint (Submonoid.powers r : Set A) P.asIdeal := by
      refine Set.disjoint_left.2 fun x hx hxP => ?_
      obtain ⟨n, rfl⟩ := hx
      exact hr (P.isPrime.mem_of_pow_mem n hxP)
    have hQ0 := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r) (Localization.Away r)
      P.asIdeal P.isPrime hd
    let Q : Ideal (Localization.Away r × AdicCompletion (Ideal.span {r}) A) :=
      (P.asIdeal.map (algebraMap A (Localization.Away r))).comap (RingHom.fst _ _)
    have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
    refine ⟨⟨Q, hQ⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap _ Q = P.asIdeal
    simp only [Q, Ideal.comap_comap]
    have : (RingHom.fst _ _).comp (algebraMap A (Localization.Away r × AdicCompletion (Ideal.span {r}) A)) =
        algebraMap A (Localization.Away r) := by
      ext a; rfl
    rw [this]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers r) _ P.isPrime hd

lemma faithfullyFlat_prod [IsNoetherianRing A] (r : A) :
    (algebraMap A (Localization.Away r × AdicCompletion (Ideal.span {r}) A)).FaithfullyFlat := by
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  have := flat_prod A (Localization.Away r) (AdicCompletion (Ideal.span {r}) A)
  exact Module.FaithfullyFlat.of_comap_surjective (comap_surjective_prod r)

/-- `Â ⧸ r Â ≅ A ⧸ r A`. -/
noncomputable def complQuotEquiv (r : A) :
    AdicCompletion (Ideal.span {r}) A ⧸ (Ideal.span {r}).map (algebraMap A (AdicCompletion (Ideal.span {r}) A))
      ≃+* A ⧸ Ideal.span {r} :=
  (Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map (Ideal.span {r}) (Submodule.fg_span_singleton r)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := (AdicCompletion.evalOneₐ (Ideal.span {r})).toRingHom)
      (AdicCompletion.evalOneₐ_surjective _))

/-- Generic freeness over a reduced Noetherian ring. -/
lemma exists_free_away [IsNoetherianRing A] [IsReduced A] [Nontrivial A] (B : Type u) [CommRing B] [Algebra A B]
    [Module.Finite A B] : ∃ r : A, r ≠ 0 ∧ Module.Free (Localization.Away r) (LocalizedModule.Away r B) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := m) bot_le
  have : p.IsPrime := hp.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization p hp _
  let : Field (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced.toField
  have := Module.finitePresentation_of_finite A B
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl B) (Localization.AtPrime p)
  refine ⟨r, fun h => hr (h ▸ p.zero_mem), hfree⟩

end algebra

/-! ### Transport and the fibre -/

section transport

/-- Transport of effectivity along isomorphisms of rings. -/
theorem essSurj_spec_of_ringIso {R C R' C' : CommRingCat.{u}} (f : R ⟶ C) (f' : R' ⟶ C') (eR : R ≅ R')
    (eC : C ≅ C') (h : f ≫ eC.hom = eR.hom ≫ f') [(finiteEtaleToDescent (Spec.map f')).EssSurj] :
    (finiteEtaleToDescent (Spec.map f)).EssSurj := by
  have hsq : Spec.map eC.hom ≫ Spec.map f = Spec.map f' ≫ Spec.map eR.hom := by
    rw [← Spec.map_comp, ← Spec.map_comp, h]
  exact essSurj_of_iso_square (Spec.map eC.hom) (Spec.map eR.hom) hsq

/-- Effectivity for every finite map with surjective `Spec` out of `A`. -/
def Good (A : CommRingCat.{u}) : Prop :=
  ∀ (B : CommRingCat.{u}) (φ : A ⟶ B), φ.hom.Finite → Surjective (Spec.map φ) →
    (finiteEtaleToDescent (Spec.map φ)).EssSurj

lemma good_of_iso {A A' : CommRingCat.{u}} (e : A ≅ A') (h : Good A') : Good A := by
  intro B φ hφ hs
  have h1 : (e.inv ≫ φ).hom.Finite := by
    refine RingHom.Finite.comp hφ (RingHom.Finite.of_surjective _ fun x => ⟨e.hom x, ?_⟩)
    change (e.hom ≫ e.inv).hom x = x
    rw [e.hom_inv_id]; rfl
  have h2 : Surjective (Spec.map (e.inv ≫ φ)) := by
    rw [Spec.map_comp]; infer_instance
  have := h B (e.inv ≫ φ) h1 h2
  exact essSurj_spec_of_ringIso φ (e.inv ≫ φ) e (Iso.refl B) (by simp)

variable {T : Type u} [CommRing T] (I : Ideal T) (B : Type u) [CommRing B] [Algebra T B]

lemma finite_fibre (h : (algebraMap T B).Finite) :
    (Ideal.quotientMap (I.map (algebraMap T B)) (algebraMap T B) Ideal.le_comap_map).Finite := by
  apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk I)
  rw [Ideal.quotientMap_comp_mk]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) h

lemma surjective_fibreHom (h : Surjective (coverHom (T := T) B)) : Surjective (fibreHom I B) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨Q, hQ⟩ := (coverHom (T := T) B).surjective (iQ I x)
  have hy : I ≤ (coverHom (T := T) B Q).asIdeal := by
    rw [hQ]
    intro a ha
    change Ideal.Quotient.mk I a ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact x.asIdeal.zero_mem
  obtain ⟨z, hz⟩ := range_iQ_map I B Q hy
  refine ⟨z, ?_⟩
  have hc : (iQ (I.map (algebraMap T B)) ≫ coverHom B) z = (fibreHom I B ≫ iQ I) z := by rw [fibre_sq]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz, hQ] at hc
  exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective hc.symm

end transport

/-! ### The three cases of the induction step -/

section cases

lemma good_of_subsingleton (A : CommRingCat.{u}) [Subsingleton A] : Good A := by
  intro B φ _ _
  have : Subsingleton B := by
    refine subsingleton_of_zero_eq_one ?_
    have h10 : (1 : A) = 0 := Subsingleton.elim _ _
    rw [← map_zero φ.hom, ← h10, map_one]
  exact finiteEtaleToDescent_essSurj_of_faithfullyFlat φ
    (RingHom.FaithfullyFlat.of_bijective ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩)

lemma good_of_nil (A : CommRingCat.{u}) [IsNoetherianRing A] (h : Good (.of (A ⧸ nilradical A))) : Good A := by
  intro B φ hφ hs
  let : Algebra A B := φ.hom.toAlgebra
  have hN : IsNilpotent (nilradical A) := IsNoetherianRing.isNilpotent_nilradical _
  have hNB : IsNilpotent ((nilradical A).map (algebraMap A B)) := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by rw [← Ideal.map_pow, hk, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩
  have := surjective_iQ hNB
  have := pullFE_iQ_isEquivalence hN
  have hcov : Surjective (coverHom (T := A) B) := hs
  have := surjective_uR (iQ ((nilradical A).map (algebraMap A B))) (iQ (nilradical A)) (fibre_sq (nilradical A) B)
  have : (finiteEtaleToDescent (fibreHom (nilradical A) B)).EssSurj :=
    h _ _ (finite_fibre (nilradical A) B hφ) (surjective_fibreHom (nilradical A) B hcov)
  exact essSurj_of_square (iQ ((nilradical A).map (algebraMap A B))) (iQ (nilradical A))
    (fibre_sq (nilradical A) B)

/-- Effectivity along `Spec` of a product map. -/
lemma essSurj_prodMap {R₁ R₂ C₁ C₂ : Type u} [CommRing R₁] [CommRing R₂] [CommRing C₁] [CommRing C₂]
    (g₁ : R₁ →+* C₁) (g₂ : R₂ →+* C₂) [(finiteEtaleToDescent (Spec.map (CommRingCat.ofHom g₁))).EssSurj]
    [(finiteEtaleToDescent (Spec.map (CommRingCat.ofHom g₂))).EssSurj] :
    (finiteEtaleToDescent (Spec.map (CommRingCat.ofHom (g₁.prodMap g₂)))).EssSurj := by
  have := essSurj_coprodMap (Spec.map (CommRingCat.ofHom g₁)) (Spec.map (CommRingCat.ofHom g₂))
  have hsq : coprodSpec C₁ C₂ ≫ Spec.map (CommRingCat.ofHom (g₁.prodMap g₂)) =
      coprod.map (Spec.map (CommRingCat.ofHom g₁)) (Spec.map (CommRingCat.ofHom g₂)) ≫ coprodSpec R₁ R₂ := by
    apply coprod.hom_ext
    · rw [coprodSpec_inl_assoc, coprod.inl_map_assoc, coprodSpec_inl, ← Spec.map_comp, ← Spec.map_comp]
      rfl
    · rw [coprodSpec_inr_assoc, coprod.inr_map_assoc, coprodSpec_inr, ← Spec.map_comp, ← Spec.map_comp]
      rfl
  exact essSurj_of_iso_square (coprodSpec C₁ C₂) (coprodSpec R₁ R₂) hsq

lemma good_of_reduced (A : CommRingCat.{u}) [IsNoetherianRing A] [IsReduced A] [Nontrivial A]
    (IH : ∀ I : Ideal A, I ≠ ⊥ → Good (.of (A ⧸ I))) : Good A := by
  intro B φ hφ hs
  let : Algebra A B := φ.hom.toAlgebra
  have : Module.Finite A B := hφ
  have hcomap : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) :=
    (specMap_surjective_iff (algebraMap A B)).1 hs
  obtain ⟨r, hr0, hfree⟩ := exists_free_away (A := A) B
  let ψ : A ⟶ CommRingCat.of (Localization.Away r × AdicCompletion (Ideal.span {r}) A) :=
    CommRingCat.ofHom (algebraMap A _)
  have hψ : ψ.hom.FaithfullyFlat := faithfullyFlat_prod r
  have := flat_specMap ψ hψ
  have := surjective_specMap ψ hψ
  have := finiteEtaleToDescent_essSurj_of_faithfullyFlat ψ hψ
  have : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff _).2 hφ
  -- the localization factor
  have hloc : (finiteEtaleToDescent (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := Localization.Away r)).toRingHom))).EssSurj := by
    have : Module.Free (Localization.Away r) (Localization.Away r ⊗[A] B) :=
      Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers r) (Localization.Away r)
        (LocalizedModule.mkLinearMap (Submonoid.powers r) B)).equiv.symm
    have hff : (algebraMap (Localization.Away r) (Localization.Away r ⊗[A] B)).FaithfullyFlat :=
      RingHom.faithfullyFlat_algebraMap_iff.2
        (Module.FaithfullyFlat.of_comap_surjective (comap_surjective_tensor A _ B hcomap))
    have := finiteEtaleToDescent_essSurj_of_faithfullyFlat (CommRingCat.ofHom _) hff
    exact essSurj_spec_of_ringIso _ (CommRingCat.ofHom (algebraMap (Localization.Away r) (Localization.Away r ⊗[A] B)))
      (Iso.refl _) (Algebra.TensorProduct.comm A B (Localization.Away r)).toRingEquiv.toCommRingCatIso
      (by ext x; rfl)
  -- the completion factor
  have hcompl : (finiteEtaleToDescent (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := A) (A := B)
        (B := AdicCompletion (Ideal.span {r}) A)).toRingHom))).EssSurj := by
    have : IsAdicComplete ((Ideal.span {r}).map (algebraMap A (AdicCompletion (Ideal.span {r}) A)))
        (AdicCompletion (Ideal.span {r}) A) :=
      AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton r)
    have hI : Ideal.span {r} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
    have hG := good_of_iso (complQuotEquiv r).toCommRingCatIso (IH _ hI)
    have hcov : Surjective (coverHom (T := AdicCompletion (Ideal.span {r}) A)
        (AdicCompletion (Ideal.span {r}) A ⊗[A] B)) :=
      (specMap_surjective_iff _).2 (comap_surjective_tensor A _ B hcomap)
    have : (finiteEtaleToDescent (fibreHom ((Ideal.span {r}).map (algebraMap A (AdicCompletion (Ideal.span {r}) A)))
        (AdicCompletion (Ideal.span {r}) A ⊗[A] B))).EssSurj :=
      hG _ _ (finite_fibre _ _ (RingHom.finite_algebraMap.2 inferInstance)) (surjective_fibreHom _ _ hcov)
    have := essSurj_of_isAdicComplete ((Ideal.span {r}).map (algebraMap A (AdicCompletion (Ideal.span {r}) A)))
      (AdicCompletion (Ideal.span {r}) A ⊗[A] B)
    exact essSurj_spec_of_ringIso _ (CommRingCat.ofHom (algebraMap (AdicCompletion (Ideal.span {r}) A)
        (AdicCompletion (Ideal.span {r}) A ⊗[A] B)))
      (Iso.refl _) (Algebra.TensorProduct.comm A B (AdicCompletion (Ideal.span {r}) A)).toRingEquiv.toCommRingCatIso
      (by ext x; rfl)
  -- the base change of the cover
  have hprod := essSurj_prodMap
    (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := Localization.Away r)).toRingHom
    (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := AdicCompletion (Ideal.span {r}) A)).toRingHom
  have hR : (finiteEtaleToDescent (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := B)
      (B := Localization.Away r × AdicCompletion (Ideal.span {r}) A)).toRingHom))).EssSurj :=
    essSurj_spec_of_ringIso _ (CommRingCat.ofHom (RingHom.prodMap
      (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := Localization.Away r)).toRingHom
      (Algebra.TensorProduct.includeRight (R := A) (A := B)
        (B := AdicCompletion (Ideal.span {r}) A)).toRingHom)) (Iso.refl _)
      (Algebra.TensorProduct.prodRight A A B (Localization.Away r)
        (AdicCompletion (Ideal.span {r}) A)).toRingEquiv.toCommRingCatIso (by ext x <;> simp [Algebra.TensorProduct.prodRight_tmul])
  have hpb : IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B)
      (B := Localization.Away r × AdicCompletion (Ideal.span {r}) A))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := B)
        (B := Localization.Away r × AdicCompletion (Ideal.span {r}) A)).toRingHom)) (Spec.map φ) (Spec.map ψ) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B _)
  have : (finiteEtaleToDescent (pullback.snd (Spec.map φ) (Spec.map ψ))).EssSurj :=
    essSurj_of_iso_square hpb.isoPullback.hom (𝟙 _) (by rw [IsPullback.isoPullback_hom_snd, Category.comp_id])
  exact essSurj_of_flat_cover (Spec.map φ) (Spec.map ψ)

lemma good_step (A : CommRingCat.{u}) [IsNoetherianRing A]
    (IH : ∀ I : Ideal A, I ≠ ⊥ → Good (.of (A ⧸ I))) : Good A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact good_of_subsingleton A
  by_cases hN : nilradical A = ⊥
  · have : IsReduced A := nilradical_eq_bot_iff.1 hN
    exact good_of_reduced A IH
  · exact good_of_nil A (IH _ hN)

end cases

/-! ### Noetherian induction -/

theorem good_quotient (A₀ : Type u) [CommRing A₀] [IsNoetherianRing A₀] (J : Ideal A₀) :
    Good (.of (A₀ ⧸ J)) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  apply good_step
  intro I hI
  let J' := I.comap (Ideal.Quotient.mk J)
  have hle : J ≤ J' := fun x hx => by
    change Ideal.Quotient.mk J x ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact I.zero_mem
  have hIJ : J'.map (Ideal.Quotient.mk J) = I := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I
  have hlt : J < J' := lt_of_le_of_ne hle (fun h => hI (by rw [← hIJ, ← h, Ideal.map_quotient_self]))
  exact good_of_iso ((Ideal.quotEquivOfEq hIJ.symm).trans
    (DoubleQuot.quotQuotEquivQuotOfLE hle)).toCommRingCatIso (ih J' hlt)

/-- **Effective descent of finite étale schemes along finite surjective maps over a Noetherian affine base.** -/
theorem essSurj_of_isNoetherianRing {A B : CommRingCat.{u}} [IsNoetherianRing A] (φ : A ⟶ B)
    (hfin : φ.hom.Finite) [Surjective (Spec.map φ)] :
    (finiteEtaleToDescent (Spec.map φ)).EssSurj :=
  good_of_iso (RingEquiv.quotientBot A).symm.toCommRingCatIso (good_quotient A ⊥) B φ hfin inferInstance

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
