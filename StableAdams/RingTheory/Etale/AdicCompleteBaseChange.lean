module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentEssSurj
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Finite étale algebras over a complete Noetherian pair

Let `T` be a Noetherian ring, `I`-adically complete. Base change
`CommAlgCat.FiniteEtale.baseChange T (T ⧸ I)`, `A ↦ (T ⧸ I) ⊗[T] A`, is an equivalence
(`baseChange_isEquivalence_of_isAdicComplete`).

* `isAdicComplete_of_finite`: finite `T`-modules are `I`-adically complete
  (`AdicCompletion.ofTensorProduct` is bijective for finite modules over Noetherian rings).
* Full and faithful: a finite étale `B` is complete along `I B`. Maps `A ⟶ B ⧸ I B` lift by
  formal smoothness of `A` (`Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`) and
  lifts are unique by formal unramifiedness and `⋂ (I B)ⁿ = 0`.
* Essentially surjective: lift a submersive presentation of `Ā` coefficientwise
  (`StableAdams.EtaleHomotopyType.Artin.LiftAlg`), invert the Jacobian (`LocAlg`, étale over `T` by
  `locPres`), and complete along `I` (`Compl`). The completion is flat over `T`, finite
  (complete Nakayama, `finite_compl`), unramified (`Ω` vanishes mod `I`, Nakayama), hence étale
  (`Algebra.Etale.of_formallyUnramified_of_flat`), and reduces to `Ā`
  (`complBaseChangeEquiv`).
-/

noncomputable section

open CategoryTheory TensorProduct CommAlgCat

universe u

namespace StableAdams.AlgebraicPermutativeCategories.FiniteSurjectiveDescent

section Complete

variable {T : Type u} [CommRing T] [IsNoetherianRing T] (I : Ideal T) [IsAdicComplete I T]

/-- A finite module over an `I`-adically complete Noetherian ring is `I`-adically complete. -/
theorem isAdicComplete_of_finite (M : Type u) [AddCommGroup M] [Module T M] [Module.Finite T M] :
    IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  have h1 : Function.Bijective (AdicCompletion.ofTensorProduct I M) :=
    AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I M
  let e : M ≃ₗ[T] AdicCompletion I T ⊗[T] M :=
    (TensorProduct.lid T M).symm ≪≫ₗ LinearEquiv.rTensor M (AdicCompletion.ofLinearEquiv I T)
  have : (AdicCompletion.of I M : M → _) = AdicCompletion.ofTensorProduct I M ∘ e := by
    funext x
    simp only [e, Function.comp_apply, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
      LinearEquiv.rTensor_tmul, AdicCompletion.ofTensorProduct_tmul]
    have : AdicCompletion.ofLinearEquiv I T 1 = 1 := by
      change AdicCompletion.of I T 1 = 1
      exact AdicCompletion.ext fun n => rfl
    rw [this, one_smul]
  rw [this]
  exact h1.comp e.bijective

/-- A finite algebra over an `I`-adically complete Noetherian ring is complete for the extended
ideal. -/
theorem isAdicComplete_map_of_finite (B : Type u) [CommRing B] [Algebra T B] [Module.Finite T B] :
    IsAdicComplete (I.map (algebraMap T B)) B :=
  (IsAdicComplete.map_algebraMap_iff (I := I) (S := B) (M := B)).2 (isAdicComplete_of_finite I B)

end Complete

section FullyFaithful

variable {T : Type u} [CommRing T] [IsNoetherianRing T] {I : Ideal T} [IsAdicComplete I T]

/-- **Lifting maps of reductions.** -/
theorem exists_baseChange_eq {A B : Type u} [CommRing A] [Algebra T A] [Algebra.Etale T A]
    [CommRing B] [Algebra T B] [Module.Finite T B]
    (φ : (T ⧸ I) ⊗[T] A →ₐ[T ⧸ I] (T ⧸ I) ⊗[T] B) :
    ∃ g : A →ₐ[T] B, Algebra.TensorProduct.map (AlgHom.id (T ⧸ I) (T ⧸ I)) g = φ := by
  have := isAdicComplete_map_of_finite I B
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  let ψ : A →ₐ[T] B ⧸ I.map (algebraMap T B) :=
    (e.symm.toAlgHom.restrictScalars T).comp ((φ.restrictScalars T).comp Algebra.TensorProduct.includeRight)
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete ψ
  refine ⟨g, ?_⟩
  apply Algebra.TensorProduct.ext'
  intro r a
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have h1 : (1 : T ⧸ I) ⊗ₜ[T] g a = φ (1 ⊗ₜ a) := by
    have := congrArg e (AlgHom.congr_fun hg a)
    simpa [ψ, e, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk] using this
  have hr : ∀ x : B, r ⊗ₜ[T] x = r • ((1 : T ⧸ I) ⊗ₜ[T] x) := fun x => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hr' : r ⊗ₜ[T] a = r • ((1 : T ⧸ I) ⊗ₜ[T] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, hr', map_smul, h1]

/-- **Uniqueness of lifts.** -/
theorem eq_of_baseChange_eq {A B : Type u} [CommRing A] [Algebra T A] [Algebra.Etale T A]
    [CommRing B] [Algebra T B] [Module.Finite T B] {f g : A →ₐ[T] B}
    (h : Algebra.TensorProduct.map (AlgHom.id (T ⧸ I) (T ⧸ I)) f =
      Algebra.TensorProduct.map (AlgHom.id (T ⧸ I) (T ⧸ I)) g) : f = g := by
  have := isAdicComplete_map_of_finite I B
  have hinf : ⨅ i, (I.map (algebraMap T B)) ^ i = ⊥ := by
    have := IsHausdorff.iInf_pow_smul (I := I.map (algebraMap T B)) (M := B) inferInstance
    simpa [smul_eq_mul, Ideal.mul_top] using this
  refine Algebra.FormallyUnramified.ext_of_iInf _ hinf fun a => ?_
  have := congrArg (fun φ => φ ((1 : T ⧸ I) ⊗ₜ[T] a)) h
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at this
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).injective
  simpa [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk] using this

variable (T I)

/-- **Base change to `T ⧸ I` is full.** -/
theorem baseChange_full_of_isAdicComplete :
    (FiniteEtale.baseChange.{u, u} T (T ⧸ I)).Full where
  map_surjective {A B} φ := by
    obtain ⟨g, hg⟩ := exists_baseChange_eq (I := I) (A := A.obj) (B := B.obj) φ.hom.hom
    refine ⟨FiniteEtale.ofHom (R := T) (S := A.obj) (T := B.obj) g, ?_⟩
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact hg

/-- **Base change to `T ⧸ I` is faithful.** -/
theorem baseChange_faithful_of_isAdicComplete :
    (FiniteEtale.baseChange.{u, u} T (T ⧸ I)).Faithful where
  map_injective {A B} f g h := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    apply eq_of_baseChange_eq (I := I)
    have := congrArg (fun φ => φ.hom.hom) h
    exact this

end FullyFaithful

section LiftEtale

open StableAdams.EtaleHomotopyType.Artin

variable {T : Type u} [CommRing T] {I : Ideal T}
  {Ā : Type u} [CommRing Ā] [Algebra (T ⧸ I) Ā] [Algebra T Ā] [IsScalarTower T (T ⧸ I) Ā]
  {ι σ : Type} [Finite σ] (P : Algebra.SubmersivePresentation (T ⧸ I) Ā ι σ)

/-- The Jacobian of the lifted (naive) presentation. -/
abbrev liftJac : LiftAlg P := (liftPre P).jacobian

/-- The lifted algebra with its Jacobian inverted. -/
abbrev LocAlg := Localization.Away (liftJac P)

lemma isUnit_liftθ_liftJac : IsUnit (liftθ P (liftJac P)) := by
  rw [liftθ_jacobian]
  exact P.jacobian_isUnit

/-- The comparison map `A_Δ ⟶ Ā`. -/
def locθ : LocAlg P →ₐ[T] Ā :=
  IsLocalization.Away.liftAlgHom (liftJac P) (f := liftθ P) (isUnit_liftθ_liftJac P)

lemma locθ_algebraMap (a : LiftAlg P) : locθ P (algebraMap (LiftAlg P) (LocAlg P) a) = liftθ P a :=
  IsLocalization.Away.lift_eq _ (isUnit_liftθ_liftJac P) a

lemma locθ_surjective : Function.Surjective (locθ P) := by
  intro x
  obtain ⟨a, rfl⟩ := liftθ_surjective P x
  exact ⟨_, locθ_algebraMap P a⟩

lemma ker_locθ_le :
    RingHom.ker (locθ P : LocAlg P →+* Ā) ≤ I.map (algebraMap T (LocAlg P)) := by
  intro x hx
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (liftJac P)) x
  have hspec := IsLocalization.mk'_spec (LocAlg P) a s
  have ha : liftθ P a = 0 := by
    rw [← locθ_algebraMap, ← hspec, map_mul, hx, zero_mul]
  have ha' : a ∈ I.map (algebraMap T (LiftAlg P)) := by
    rw [← ker_liftθ P]
    exact ha
  have : algebraMap (LiftAlg P) (LocAlg P) a ∈ I.map (algebraMap T (LocAlg P)) := by
    have := Ideal.mem_map_of_mem (algebraMap (LiftAlg P) (LocAlg P)) ha'
    rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
  show IsLocalization.mk' (LocAlg P) a s ∈ _
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ this

lemma le_ker_locθ :
    I.map (algebraMap T (LocAlg P)) ≤ RingHom.ker (locθ P : LocAlg P →+* Ā) := by
  rw [Ideal.map_le_iff_le_comap]
  intro i hi
  rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.commutes,
    IsScalarTower.algebraMap_apply T (T ⧸ I) Ā, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 hi, map_zero]

lemma ker_locθ :
    RingHom.ker (locθ P : LocAlg P →+* Ā) = I.map (algebraMap T (LocAlg P)) :=
  le_antisymm (ker_locθ_le P) (le_ker_locθ P)

/-- **The submersive presentation of `A_Δ` over `T`.** -/
def locPres : Algebra.SubmersivePresentation T (LocAlg P) (Unit ⊕ ι) (Unit ⊕ σ) where
  __ := (Algebra.PreSubmersivePresentation.localizationAway (LocAlg P) (liftJac P)).comp
    (liftPre P)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)

omit [Algebra T Ā] [IsScalarTower T (T ⧸ I) Ā] in
lemma etale_locAlg [Finite ι] (hd : P.dimension = 0) : Algebra.Etale T (LocAlg P) := by
  rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero]
  refine (locPres P).isStandardSmoothOfRelativeDimension ?_
  change ((Algebra.PreSubmersivePresentation.localizationAway (LocAlg P) (liftJac P)).comp
    (liftPre P)).dimension = 0
  rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  have h1 : (Algebra.PreSubmersivePresentation.localizationAway (LocAlg P)
      (liftJac P)).dimension = 0 := by
    simp [Algebra.Presentation.dimension]
  have h2 : (liftPre P).dimension = 0 := hd
  rw [h1, h2]

instance [Finite ι] [IsNoetherianRing T] : IsNoetherianRing (LocAlg P) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (liftJac P)) _ inferInstance

end LiftEtale

section Completion

variable {T : Type u} [CommRing T] {I : Ideal T}
  {A : Type u} [CommRing A] [Algebra T A]
  {Ā : Type u} [CommRing Ā] [Algebra (T ⧸ I) Ā] [Algebra T Ā] [IsScalarTower T (T ⧸ I) Ā]
  (θ : A →ₐ[T] Ā) (hθ : Function.Surjective θ) (hker : RingHom.ker θ = I.map (algebraMap T A))

/-- The completion `Â` of `A` along `I · A`. -/
abbrev Compl (A : Type u) [CommRing A] [Algebra T A] (I : Ideal T) :=
  AdicCompletion (I.map (algebraMap T A)) A

instance : IsScalarTower T A (Compl A I) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

include hθ hker in
/-- `A ⧸ I A ≃ Ā`. -/
def quotEquiv : (A ⧸ I.map (algebraMap T A)) ≃ₐ[T] Ā :=
  (Ideal.quotientEquivAlgOfEq T hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hθ)

/-- The comparison map `Â ⟶ Ā`. -/
def complθ : Compl A I →ₐ[T] Ā :=
  (quotEquiv θ hθ hker).toAlgHom.comp
    ((AdicCompletion.evalOneₐ (I.map (algebraMap T A))).restrictScalars T)

omit [Algebra (T ⧸ I) Ā] [IsScalarTower T (T ⧸ I) Ā] in
lemma complθ_surjective : Function.Surjective (complθ θ hθ hker) :=
  (quotEquiv θ hθ hker).surjective.comp (AdicCompletion.evalOneₐ_surjective _)

omit [Algebra (T ⧸ I) Ā] [IsScalarTower T (T ⧸ I) Ā] in
lemma ker_complθ [IsNoetherianRing A] :
    RingHom.ker (complθ θ hθ hker : Compl A I →+* Ā) = I.map (algebraMap T (Compl A I)) := by
  have hfg : (I.map (algebraMap T A)).FG := IsNoetherian.noetherian _
  have h1 : RingHom.ker (complθ θ hθ hker : Compl A I →+* Ā) =
      RingHom.ker (AdicCompletion.evalOneₐ (I.map (algebraMap T A))).toRingHom := by
    ext x
    simp only [RingHom.mem_ker, complθ, AlgHom.coe_toRingHom, AlgHom.coe_comp,
      Function.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom]
    exact map_eq_zero_iff _ (quotEquiv θ hθ hker).injective
  rw [h1]
  refine (AdicCompletion.ker_evalOneₐ_eq_map _ hfg).trans ?_
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]

/-- **The base change of the completion is `Ā`.** -/
def complBaseChangeEquiv [IsNoetherianRing A] : (T ⧸ I) ⊗[T] Compl A I ≃ₐ[T ⧸ I] Ā :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Compl A I) I).symm.trans
    (AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      ((Ideal.quotientEquivAlgOfEq T (ker_complθ θ hθ hker).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (complθ_surjective θ hθ hker))))

variable [IsNoetherianRing T] [IsAdicComplete I T]

omit [IsNoetherianRing T] [IsAdicComplete I T] in
lemma isAdicComplete_compl [IsNoetherianRing A] : IsAdicComplete I (Compl A I) := by
  have hfg : (I.map (algebraMap T A)).FG := IsNoetherian.noetherian _
  have := AdicCompletion.isAdicComplete (M := A) hfg
  exact (IsAdicComplete.map_algebraMap_iff (R := T) (S := A) (I := I) (M := Compl A I)).1 this

include θ hθ hker in
lemma finite_compl [IsNoetherianRing A] [Module.Finite (T ⧸ I) Ā] :
    Module.Finite T (Compl A I) := by
  have := isAdicComplete_compl (I := I) (A := A)
  have : Module.Finite T Ā := Module.Finite.trans (T ⧸ I) Ā
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' T Ā
  obtain ⟨h, hh⟩ := Module.projective_lifting_property
    ((complθ θ hθ hker).toLinearMap) g (complθ_surjective θ hθ hker)
  have := isAdicComplete_of_finite I (Fin n → T)
  have hsurj : Function.Surjective h := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro c
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨t, ht⟩ := hg (complθ θ hθ hker c)
    refine ⟨t, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
      ← ker_complθ θ hθ hker, RingHom.mem_ker, map_sub]
    have := LinearMap.congr_fun hh t
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply] at this
    rw [AlgHom.coe_toRingHom, this, ht, sub_self]
  exact Module.Finite.of_surjective h hsurj

omit [IsNoetherianRing T] [IsAdicComplete I T] in
lemma flat_compl [IsNoetherianRing A] [Module.Flat T A] : Module.Flat T (Compl A I) :=
  Module.Flat.trans T A (Compl A I)

omit [IsNoetherianRing T] in
include θ hθ hker in
lemma formallyUnramified_compl [IsNoetherianRing A] [Algebra.FormallyUnramified (T ⧸ I) Ā]
    [Module.Finite T (Compl A I)] : Algebra.FormallyUnramified T (Compl A I) := by
  let := Algebra.TensorProduct.rightAlgebra (R := T) (A := T ⧸ I) (B := Compl A I)
  have hU : Algebra.FormallyUnramified (T ⧸ I) ((T ⧸ I) ⊗[T] Compl A I) :=
    .of_equiv (complBaseChangeEquiv θ hθ hker).symm
  let e := KaehlerDifferential.tensorKaehlerEquivBase T (T ⧸ I) (Compl A I)
    ((T ⧸ I) ⊗[T] Compl A I)
  have h1 : Subsingleton ((T ⧸ I) ⊗[T] Ω[Compl A I⁄T]) := e.toEquiv.subsingleton
  have h2 : Subsingleton (Ω[Compl A I⁄T] ⧸ (I • ⊤ : Submodule T Ω[Compl A I⁄T])) :=
    (TensorProduct.quotTensorEquivQuotSMul _ I).symm.toEquiv.subsingleton
  rw [Submodule.Quotient.subsingleton_iff] at h2
  have hfin : Module.Finite T Ω[Compl A I⁄T] := Module.Finite.trans (Compl A I) _
  have h3 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I ⊤ hfin.fg_top h2.ge
    (IsAdicComplete.le_jacobson_bot I)
  exact ⟨subsingleton_of_forall_eq 0 fun x => by
    have : x ∈ (⊤ : Submodule T Ω[Compl A I⁄T]) := Submodule.mem_top
    rw [h3] at this
    exact this⟩

end Completion

section EssSurj

variable (T : Type u) [CommRing T] [IsNoetherianRing T] (I : Ideal T) [IsAdicComplete I T]

open StableAdams.EtaleHomotopyType.Artin in
/-- **Base change to `T ⧸ I` is essentially surjective.** -/
theorem baseChange_essSurj_of_isAdicComplete :
    (FiniteEtale.baseChange.{u, u} T (T ⧸ I)).EssSurj where
  mem_essImage Ā := by
    have hét : Algebra.Etale (T ⧸ I) Ā.obj := Ā.property.2
    rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero] at hét
    obtain ⟨ι, σ, _, _, P, hP⟩ := hét.out
    let : Algebra T Ā.obj := Algebra.compHom Ā.obj (Ideal.Quotient.mk I)
    have : IsScalarTower T (T ⧸ I) Ā.obj := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := etale_locAlg P hP
    have : Module.Flat T (LocAlg P) := inferInstance
    have hθ := locθ_surjective P
    have hker := ker_locθ P
    have : Module.Finite T (Compl (LocAlg P) I) := finite_compl (locθ P) hθ hker
    have : Module.Flat T (Compl (LocAlg P) I) := flat_compl
    have : Algebra.FormallyUnramified T (Compl (LocAlg P) I) :=
      formallyUnramified_compl (locθ P) hθ hker
    have : Algebra.FinitePresentation T (Compl (LocAlg P) I) :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Algebra.Etale T (Compl (LocAlg P) I) := Algebra.Etale.of_formallyUnramified_of_flat
    exact ⟨FiniteEtale.of T (Compl (LocAlg P) I),
      ⟨FiniteEtale.isoMk (complBaseChangeEquiv (locθ P) hθ hker)⟩⟩

/-- **Finite étale algebras over a complete Noetherian pair.** For a Noetherian ring `T`,
`I`-adically complete, base change `A ↦ (T ⧸ I) ⊗[T] A` is an equivalence between finite étale
`T`-algebras and finite étale `T ⧸ I`-algebras. -/
theorem baseChange_isEquivalence_of_isAdicComplete {T : Type u} [CommRing T] [IsNoetherianRing T]
    (I : Ideal T) [IsAdicComplete I T] :
    (CommAlgCat.FiniteEtale.baseChange.{u, u} T (T ⧸ I)).IsEquivalence :=
  have := baseChange_essSurj_of_isAdicComplete T I
  have := baseChange_full_of_isAdicComplete T I
  have := baseChange_faithful_of_isAdicComplete T I
  { }

end EssSurj

end StableAdams.AlgebraicPermutativeCategories.FiniteSurjectiveDescent
