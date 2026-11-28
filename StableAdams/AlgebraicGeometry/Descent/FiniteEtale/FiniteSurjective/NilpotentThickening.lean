module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentEssSurj
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.MapDescent

@[expose] public section

/-!
# Finite étale schemes along a nilpotent thickening (E1)

This file uses the algebra theorem `StableAdams.EtaleHomotopyType.Artin.baseChange_essSurj`
and the cover sections, pushout square and Spec pullback square, stated for an
arbitrary ring and `FiniteSurjectiveDescent.pullFE`.

For a commutative ring `R : Type u`, an ideal `I` with `IsNilpotent I` and the actual
`iQ : Spec (R ⧸ I) ⟶ Spec R` (`Spec` of the quotient map, contravariant direction):

* `covφ`, `isoSpec_hom_covφ`: a finite étale `V ⟶ Spec A` is `Spec Γ(V, ⊤)` over `Spec A`;
* `surjective_iQ`: `iQ` is surjective (every prime contains the nilpotent `I`);
* `liftU`, `liftIso`: for every finite étale `V` over `Spec (R ⧸ I)`, an actual finite étale `U` over `Spec R` and an
  isomorphism `(pullFE iQ).obj U ≅ V` over `Spec (R ⧸ I)`, built from the Spec pullback square of the tensor-product
  pushout square;
* **`pullFE_iQ_isEquivalence`**: `(pullFE iQ).IsEquivalence` (faithful by `finiteEtaleToDescent_faithful`, full by `descend_map` with the
  trivial kernel pair of a monomorphism, essentially surjective by the above).

The universe is the single universe `u` of `baseChange_essSurj` (`Scheme.{u}`, `R : Type u`).
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

/-! ### A finite étale scheme over an affine base is the spectrum of its sections -/

section cover

variable {A : CommRingCat.{u}} {V : Scheme.{u}} (g : V ⟶ Spec A)

/-- The structure map `A ⟶ Γ(V, ⊤)`. -/
noncomputable def covφ : A ⟶ Γ(V, ⊤) := (Scheme.ΓSpecIso A).inv ≫ g.appTop

lemma isoSpec_hom_covφ [IsAffine V] : V.isoSpec.hom ≫ Spec.map (covφ g) = g := by
  rw [covφ, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
    Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

lemma covφ_finite [IsFinite g] : (covφ g).hom.Finite := by
  have : IsAffine V := isAffine_of_isAffineHom g
  exact RingHom.Finite.comp (Scheme.Hom.finite_appTop g)
    (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.surjective)

lemma covφ_etale [IsFinite g] [Etale g] : (covφ g).hom.Etale := by
  have : IsAffine V := isAffine_of_isAffineHom g
  have h1 : (g.appTop).hom.Etale := HasRingHomProperty.appTop (P := @Etale) g ‹_›
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.bijective) h1

end cover

/-! ### The nilpotent thickening -/

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- `Spec (R ⧸ I) ⟶ Spec R`. -/
noncomputable abbrev iQ (I : Ideal R) : Spec (.of (R ⧸ I)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I)))

/-- **The thickening is surjective.** -/
theorem surjective_iQ (hI : IsNilpotent I) : Surjective (iQ I) := by
  refine ⟨fun x => ?_⟩
  have hx : x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    intro r hr
    obtain ⟨n, hn⟩ := hI
    have h0 : r ^ n = 0 := by
      have := Ideal.pow_mem_pow hr n
      rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact x.isPrime.mem_of_pow_mem n (h0 ▸ x.asIdeal.zero_mem)
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy⟩

instance : IsClosedImmersion (iQ I) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-! ### Essential surjectivity from the algebra theorem -/

section ess

variable (hI : IsNilpotent I) (V : FiniteEtaleOver (Spec (.of (R ⧸ I))))

instance isAffine_V : IsAffine V.obj.left := isAffine_of_isAffineHom V.obj.hom

/-- The section algebra of `V` as a finite étale `R ⧸ I`-algebra. -/
noncomputable def secAlg : CommAlgCat.FiniteEtale.{u} (R ⧸ I) :=
  letI : Algebra (R ⧸ I) Γ(V.obj.left, ⊤) := (covφ V.obj.hom).hom.toAlgebra
  haveI : Module.Finite (R ⧸ I) Γ(V.obj.left, ⊤) := covφ_finite V.obj.hom
  haveI : Algebra.Etale (R ⧸ I) Γ(V.obj.left, ⊤) := covφ_etale V.obj.hom
  CommAlgCat.FiniteEtale.of (R ⧸ I) Γ(V.obj.left, ⊤)

/-- The lifted finite étale `R`-algebra (from `StableAdams.EtaleHomotopyType.Artin.baseChange_essSurj`). -/
noncomputable def liftAlg : CommAlgCat.FiniteEtale.{u} R :=
  have := StableAdams.EtaleHomotopyType.Artin.baseChange_essSurj hI
  (CommAlgCat.FiniteEtale.baseChange.{u, u} R (R ⧸ I)).objPreimage (secAlg V)

/-- The algebra isomorphism `(R ⧸ I) ⊗[R] C ≃ Γ(V, ⊤)`. -/
noncomputable def liftEquiv : (R ⧸ I) ⊗[R] (liftAlg hI V) ≃ₐ[R ⧸ I] (secAlg V).obj :=
  have := StableAdams.EtaleHomotopyType.Artin.baseChange_essSurj hI
  CommAlgCat.algEquivOfIso ((ObjectProperty.ι _).mapIso
    ((CommAlgCat.FiniteEtale.baseChange.{u, u} R (R ⧸ I)).objObjPreimageIso (secAlg V)))

/-- The comparison `C ⟶ Γ(V, ⊤)`. -/
noncomputable def liftθ : liftAlg hI V →+* Γ(V.obj.left, ⊤) :=
  (liftEquiv hI V).toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

/-- **The tensor-product pushout square.** -/
theorem isPushout_lift : IsPushout (CommRingCat.ofHom (algebraMap R (R ⧸ I)))
    (CommRingCat.ofHom (algebraMap R (liftAlg hI V))) (covφ V.obj.hom) (CommRingCat.ofHom (liftθ hI V)) := by
  refine (CommRingCat.isPushout_tensorProduct R (R ⧸ I) (liftAlg hI V)).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (liftEquiv hI V).toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    exact (liftEquiv hI V).commutes r
  · rfl

/-- The lifted finite étale scheme over `Spec R`. -/
noncomputable def liftU : FiniteEtaleOver (Spec (.of R)) :=
  ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (liftAlg hI V)))),
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance),
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)⟩

/-- **The Spec pullback square.** -/
theorem isPullback_lift : IsPullback (Spec.map (CommRingCat.ofHom (liftθ hI V))) (Spec.map (covφ V.obj.hom))
    (Spec.map (CommRingCat.ofHom (algebraMap R (liftAlg hI V)))) (iQ I) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_lift hI V)).flip

/-- **The essential-surjectivity witness**: `(pullFE iQ).obj (liftU V) ≅ V` over `Spec (R ⧸ I)`. -/
noncomputable def liftIso : (pullFE (iQ I)).obj (liftU hI V) ≅ V :=
  ObjectProperty.isoMk _ (Over.isoMk ((isPullback_lift hI V).isoPullback.symm ≪≫ V.obj.left.isoSpec.symm) (by
    have h1 : V.obj.left.isoSpec.inv ≫ V.obj.hom = Spec.map (covφ V.obj.hom) := by
      rw [Iso.inv_comp_eq, isoSpec_hom_covφ]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h1]
    exact (isPullback_lift hI V).isoPullback_inv_snd))

end ess

section equiv

variable (hI : IsNilpotent I)

include hI in
/-- **Essential surjectivity** of `pullFE iQ`. -/
theorem pullFE_iQ_essSurj : (pullFE (iQ I)).EssSurj := ⟨fun V => ⟨liftU hI V, ⟨liftIso hI V⟩⟩⟩

include hI in
/-- **Fullness** of `pullFE iQ` (descent along the monomorphism `iQ`, whose kernel pair is trivial). -/
theorem pullFE_iQ_full : (pullFE (iQ I)).Full where
  map_surjective {U₁ U₂} g := by
    have := surjective_iQ hI
    have hmono : pullback.fst (pullback.fst U₁.obj.hom (iQ I)) (pullback.fst U₁.obj.hom (iQ I)) =
        pullback.snd (pullback.fst U₁.obj.hom (iQ I)) (pullback.fst U₁.obj.hom (iQ I)) :=
      fst_eq_snd_of_mono_eq _
    have hh : pullback.fst U₁.obj.hom (iQ I) ≫ U₁.obj.hom =
        (g.hom.left ≫ pullback.fst U₂.obj.hom (iQ I)) ≫ U₂.obj.hom := by
      have hw : g.hom.left ≫ pullback.snd U₂.obj.hom (iQ I) = pullback.snd U₁.obj.hom (iQ I) := Over.w g.hom
      rw [pullback.condition, Category.assoc, pullback.condition, ← Category.assoc]
      erw [hw]
    obtain ⟨φ, hφb, hφq⟩ := descend_map (pullback.fst U₁.obj.hom (iQ I)) U₂.obj.hom U₁.obj.hom
      (g.hom.left ≫ pullback.fst U₂.obj.hom (iQ I)) hh (by rw [hmono])
    refine ⟨ObjectProperty.homMk (Over.homMk φ hφb), ?_⟩
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    show pullback.lift (pullback.fst U₁.obj.hom (iQ I) ≫ φ) (pullback.snd _ _) _ = g.hom.left
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hφq]; rfl
    · rw [pullback.lift_snd]; exact (Over.w g.hom).symm

include hI in
/-- **`pullFE` along a nilpotent thickening is an equivalence.** -/
theorem pullFE_iQ_isEquivalence : (pullFE (iQ I)).IsEquivalence := by
  have := surjective_iQ hI
  have := pullFE_iQ_full hI
  have := pullFE_iQ_essSurj hI
  have : (pullFE (iQ I)).Faithful := ⟨fun {_ _} φ φ' h => pullFE_map_injective (iQ I) φ φ' h⟩
  exact { }

end equiv

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
