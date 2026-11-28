module

public import StableAdams.RingTheory.Flat.FaithfullyFlat.Comonadic
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.BaseChange
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.NilpotentThickening
import Mathlib.RingTheory.Etale.Descent
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Effective faithfully flat descent of finite étale schemes (E3)

For a faithfully flat `f : A ⟶ A'` and `g = Spec.map f`:

* `datumCoalg D`: a descent datum `D : Datum g` gives a coalgebra for the base-change comonad of
  `Under.mapPushoutAdj f` on `Γ(D.V, ⊤)` (the structure map is the action of `D.θ`, read through the Spec pullback square
  of the pushout); its counit law is the diagonal condition and its coassociativity is the cocycle condition;
* the comonadicity of faithfully flat base change (`comparison_isEquivalence`) then produces the descended algebra.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

variable {A A' : CommRingCat.{u}} (f : A ⟶ A')

/-- The Spec pullback square of a pushout of rings along `f`. -/
lemma isPullback_pushout {M : CommRingCat.{u}} (h : A ⟶ M) :
    IsPullback (Spec.map (pushout.inl h f)) (Spec.map (pushout.inr h f)) (Spec.map h) (Spec.map f) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (IsPushout.of_hasPushout h f)

lemma spec_pushout_w {M : CommRingCat.{u}} (h : A ⟶ M) :
    Spec.map (pushout.inl h f) ≫ Spec.map h = Spec.map (pushout.inr h f) ≫ Spec.map f :=
  (isPullback_pushout f h).w

/-- The comonad of faithfully flat base change. -/
noncomputable abbrev bc : Comonad (Under A') := (Under.mapPushoutAdj f).toComonad

section coalg

variable {f} (D : Datum (Spec.map f))

/-- The ring of the descent datum, under `A'`. -/
noncomputable abbrev datumRing : Under A' := Under.mk (covφ D.V.obj.hom)

instance : IsAffine D.V.obj.left := isAffine_of_isAffineHom D.V.obj.hom

lemma isoSpec_inv_hom : D.V.obj.left.isoSpec.inv ≫ D.V.obj.hom = Spec.map (covφ D.V.obj.hom) := by
  rw [Iso.inv_comp_eq, isoSpec_hom_covφ]

/-- The pushout ring `Γ(V) ⊗_A A'`. -/
noncomputable abbrev Pr : CommRingCat.{u} := pushout (f ≫ covφ D.V.obj.hom) f

/-- The point of `R` carried by `Spec Pr`. -/
noncomputable def prR : Spec (Pr D) ⟶ R (Spec.map f) :=
  pullback.lift (Spec.map (pushout.inl _ _) ≫ Spec.map (covφ D.V.obj.hom)) (Spec.map (pushout.inr _ _)) (by
    rw [Category.assoc, ← Spec.map_comp]; exact spec_pushout_w f _)

@[reassoc (attr := simp)] lemma prR_p₁ :
    prR D ≫ p₁ (Spec.map f) = Spec.map (pushout.inl _ _) ≫ Spec.map (covφ D.V.obj.hom) := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma prR_p₂ : prR D ≫ p₂ (Spec.map f) = Spec.map (pushout.inr _ _) :=
  pullback.lift_snd _ _ _

lemma prV_cond : (Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) ≫ D.V.obj.left.isoSpec.inv) ≫ D.V.obj.hom =
    prR D ≫ p₁ (Spec.map f) := by
  rw [Category.assoc, isoSpec_inv_hom, prR_p₁]

/-- The action of `θ` on the universal point of `Spec Pr`. -/
noncomputable def prψ : Spec (Pr D) ⟶ D.V.obj.left :=
  act D.V.obj D.θ.hom (Spec.map (pushout.inl _ _) ≫ D.V.obj.left.isoSpec.inv) (prR D) (prV_cond D)

lemma prψ_hom : prψ D ≫ D.V.obj.hom = Spec.map (pushout.inr _ _) := by
  rw [prψ, act_hom, prR_p₂]

/-- The coalgebra structure map `Γ(V) ⟶ Γ(V) ⊗_A A'`. -/
noncomputable def aR : Γ(D.V.obj.left, ⊤) ⟶ Pr D := Spec.preimage (prψ D ≫ D.V.obj.left.isoSpec.hom)

lemma spec_aR : Spec.map (aR D) = prψ D ≫ D.V.obj.left.isoSpec.hom := Spec.map_preimage _

lemma covφ_aR : covφ D.V.obj.hom ≫ aR D = pushout.inr (f ≫ covφ D.V.obj.hom) f := by
  apply Spec.map_injective
  rw [Spec.map_comp, spec_aR, Category.assoc, isoSpec_hom_covφ, prψ_hom]

/-- **The coalgebra of a descent datum.** -/
noncomputable def datumCoalgA : datumRing D ⟶ (bc f).obj (datumRing D) :=
  Under.homMk (aR D) (covφ_aR D)

lemma comp_prψ {Y : Scheme.{u}} (k : Y ⟶ Spec (Pr D)) :
    k ≫ prψ D = act D.V.obj D.θ.hom (k ≫ Spec.map (pushout.inl _ _) ≫ D.V.obj.left.isoSpec.inv) (k ≫ prR D)
      (by rw [Category.assoc, Category.assoc, isoSpec_inv_hom, Category.assoc, prR_p₁]) := by
  rw [prψ, comp_act]

/-- **Counit law** (from the diagonal condition). -/
lemma datumCoalgA_counit : datumCoalgA D ≫ (bc f).ε.app (datumRing D) = 𝟙 _ := by
  ext : 1
  change aR D ≫ pushout.desc (𝟙 _) (covφ D.V.obj.hom) _ = 𝟙 _
  apply Spec.map_injective
  rw [Spec.map_comp, spec_aR, Spec.map_id, ← Category.assoc, comp_prψ]
  have h1 : Spec.map (pushout.desc (𝟙 _) (covφ D.V.obj.hom) (by simp)) ≫ Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) = 𝟙 _ := by
    rw [← Spec.map_comp, pushout.inl_desc, Spec.map_id]
  have h2 : Spec.map (pushout.desc (𝟙 _) (covφ D.V.obj.hom) (by simp)) ≫ prR D =
      Spec.map (covφ D.V.obj.hom) ≫ Δ (Spec.map f) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, prR_p₁, ← Category.assoc, h1, Category.id_comp, Category.assoc,
        pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, prR_p₂, ← Spec.map_comp, pushout.inr_desc, Category.assoc, pullback.diagonal_snd,
        Category.comp_id]
  rw [act_congr _ _ (by rw [← Category.assoc, h1, Category.id_comp]) h2, D.act_diag]
  · exact D.V.obj.left.isoSpec.inv_hom_id
  · rw [← Category.assoc, isoSpec_inv_hom]

/-- The second pushout `Pr ⊗_A A'`. -/
noncomputable abbrev Pr₂ : CommRingCat.{u} := pushout (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f) f

/-- The comultiplication on rings. -/
noncomputable def δR : Pr D ⟶ Pr₂ D := ((bc f).δ.app (datumRing D)).right
/-- The base change of the coalgebra map on rings. -/
noncomputable def TaR : Pr D ⟶ Pr₂ D := ((bc f).map (datumCoalgA D)).right

lemma inl_δR : pushout.inl (f ≫ covφ D.V.obj.hom) f ≫ δR D =
    pushout.inl (f ≫ covφ D.V.obj.hom) f ≫ pushout.inl (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f) f := by
  simp [δR, Adjunction.toComonad]

lemma inr_δR : pushout.inr (f ≫ covφ D.V.obj.hom) f ≫ δR D =
    pushout.inr (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f) f := by
  simp [δR, Adjunction.toComonad]

lemma inl_TaR : pushout.inl (f ≫ covφ D.V.obj.hom) f ≫ TaR D =
    aR D ≫ pushout.inl (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f) f := by
  simp [TaR, Adjunction.toComonad, datumCoalgA]

lemma inr_TaR : pushout.inr (f ≫ covφ D.V.obj.hom) f ≫ TaR D =
    pushout.inr (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f) f := by
  simp [TaR, Adjunction.toComonad, datumCoalgA]

/-- **Coassociativity** (from the cocycle condition). -/
lemma datumCoalgA_coassoc :
    datumCoalgA D ≫ (bc f).δ.app (datumRing D) = datumCoalgA D ≫ (bc f).map (datumCoalgA D) := by
  ext : 1
  simp only [Under.comp_right]
  change aR D ≫ δR D = aR D ≫ TaR D
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, spec_aR, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ D.V.obj.left.isoSpec.hom) ?_
  -- the two composites `Spec Pr₂ ⟶ V`
  let L₂ := Spec.map (pushout.inl (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f) f)
  let R₂ := Spec.map (pushout.inr (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f) f)
  have hw₂ : L₂ ≫ Spec.map (pushout.inr (f ≫ covφ D.V.obj.hom) f) ≫ Spec.map f = R₂ ≫ Spec.map f := by
    have := spec_pushout_w f (f ≫ pushout.inr (f ≫ covφ D.V.obj.hom) f)
    rw [Spec.map_comp] at this
    exact this
  let x₁ := L₂ ≫ Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) ≫ Spec.map (covφ D.V.obj.hom)
  let x₂ := L₂ ≫ Spec.map (pushout.inr (f ≫ covφ D.V.obj.hom) f)
  have hw₁ := spec_pushout_w f (f ≫ covφ D.V.obj.hom)
  rw [Spec.map_comp] at hw₁
  have h12 : x₁ ≫ Spec.map f = x₂ ≫ Spec.map f := by
    simp only [x₁, x₂, Category.assoc, hw₁]
  have h23 : x₂ ≫ Spec.map f = R₂ ≫ Spec.map f := by
    simp only [x₂, Category.assoc]; exact hw₂
  let t : Spec (Pr₂ D) ⟶ T (Spec.map f) :=
    pullback.lift (pullback.lift x₁ x₂ h12) (pullback.lift x₂ R₂ h23) (by
      rw [pullback.lift_snd, pullback.lift_fst])
  let v := L₂ ≫ Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) ≫ D.V.obj.left.isoSpec.inv
  have hv : v ≫ D.V.obj.hom = x₁ := by simp only [v, x₁, Category.assoc, isoSpec_inv_hom]
  have ht12 : t ≫ q₁₂ (Spec.map f) = pullback.lift x₁ x₂ h12 := pullback.lift_fst _ _ _
  have ht23 : t ≫ q₂₃ (Spec.map f) = pullback.lift x₂ R₂ h23 := pullback.lift_snd _ _ _
  have ht13 : t ≫ q₁₃ (Spec.map f) = pullback.lift x₁ R₂ (h12.trans h23) := by
    refine pullback.hom_ext (f := Spec.map f) (g := Spec.map f) ?_ ?_
    · rw [Category.assoc, q₁₃_p₁, pullback.lift_fst, ← Category.assoc, ht12, pullback.lift_fst]
    · rw [Category.assoc, q₁₃_p₂, pullback.lift_snd, ← Category.assoc, ht23, pullback.lift_snd]
  -- left-hand side
  have eL1 : Spec.map (δR D) ≫ Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) =
      L₂ ≫ Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) := by
    rw [← Spec.map_comp, inl_δR, Spec.map_comp]
  have eL2 : Spec.map (δR D) ≫ Spec.map (pushout.inr (f ≫ covφ D.V.obj.hom) f) = R₂ := by
    rw [← Spec.map_comp, inr_δR]
  have hL : Spec.map (δR D) ≫ prψ D =
      act D.V.obj D.θ.hom v (pullback.lift x₁ R₂ (h12.trans h23)) (by rw [hv, pullback.lift_fst]) := by
    rw [comp_prψ]
    refine act_congr _ _ (by rw [← Category.assoc]; rw [eL1]; rw [Category.assoc]) ?_
    refine pullback.hom_ext (f := Spec.map f) (g := Spec.map f) ?_ ?_
    · rw [Category.assoc]; rw [prR_p₁]; rw [← Category.assoc]; rw [eL1]; rw [pullback.lift_fst, Category.assoc]
    · rw [Category.assoc]; rw [prR_p₂]; rw [eL2]; rw [pullback.lift_snd]
  -- right-hand side
  have eR1 : Spec.map (TaR D) ≫ Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) =
      L₂ ≫ prψ D ≫ D.V.obj.left.isoSpec.hom := by
    rw [← Spec.map_comp, inl_TaR, Spec.map_comp, spec_aR]
  have eR2 : Spec.map (TaR D) ≫ Spec.map (pushout.inr (f ≫ covφ D.V.obj.hom) f) = R₂ := by
    rw [← Spec.map_comp, inr_TaR]
  have hψ : L₂ ≫ prψ D = act D.V.obj D.θ.hom v (pullback.lift x₁ x₂ h12) (by rw [hv, pullback.lift_fst]) := by
    rw [comp_prψ]
    refine act_congr _ _ (by simp only [v, Category.assoc]) ?_
    refine pullback.hom_ext (f := Spec.map f) (g := Spec.map f) ?_ ?_
    · rw [Category.assoc, prR_p₁, pullback.lift_fst]
    · rw [Category.assoc, prR_p₂, pullback.lift_snd]
  have hR : Spec.map (TaR D) ≫ prψ D =
      act D.V.obj D.θ.hom (L₂ ≫ prψ D) (pullback.lift x₂ R₂ h23) (by
        rw [Category.assoc, prψ_hom, pullback.lift_fst]) := by
    rw [comp_prψ]
    refine act_congr _ _ (by rw [← Category.assoc]; rw [eR1]; rw [Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]) ?_
    refine pullback.hom_ext (f := Spec.map f) (g := Spec.map f) ?_ ?_
    · rw [Category.assoc]; rw [prR_p₁]; rw [← Category.assoc]; rw [eR1]
      rw [pullback.lift_fst, Category.assoc, Category.assoc, isoSpec_hom_covφ, prψ_hom]
    · rw [Category.assoc]; rw [prR_p₂]; rw [eR2]; rw [pullback.lift_snd]
  rw [hL, hR, act_congr _ _ hψ rfl]
  exact (D.act_cocycle v t _ _ _ ht12.symm ht23.symm ht13.symm _ _ _).symm

/-- **The coalgebra of a descent datum** for the faithfully flat base-change comonad. -/
noncomputable def datumCoalg : (bc f).Coalgebra where
  A := datumRing D
  a := datumCoalgA D
  counit := datumCoalgA_counit D
  coassoc := datumCoalgA_coassoc D

end coalg

/-! ### Components of the comonad -/

/-- The coalgebra map of the comparison coalgebra on rings. -/
noncomputable def aC (C : Under A) :
    pushout C.hom f ⟶ pushout (f ≫ pushout.inr C.hom f) f :=
  ((Comonad.comparison (Under.mapPushoutAdj f)).obj C).a.right

lemma inl_aC (C : Under A) : pushout.inl C.hom f ≫ aC f C =
    pushout.inl C.hom f ≫ pushout.inl (f ≫ pushout.inr C.hom f) f := by
  simp [aC]

lemma inr_aC (C : Under A) : pushout.inr C.hom f ≫ aC f C = pushout.inr (f ≫ pushout.inr C.hom f) f := by
  simp [aC]

/-! ### The descended object -/

section effective

variable {f} (hf : f.hom.FaithfullyFlat) (D : Datum (Spec.map f))

include hf in
/-- The descended algebra. -/
noncomputable def descAlg : Under A :=
  have := comparison_isEquivalence f hf
  (Comonad.comparison (Under.mapPushoutAdj f)).objPreimage (datumCoalg D)

/-- The coalgebra isomorphism. -/
noncomputable def descIso : (Comonad.comparison (Under.mapPushoutAdj f)).obj (descAlg hf D) ≅ datumCoalg D :=
  have := comparison_isEquivalence f hf
  (Comonad.comparison (Under.mapPushoutAdj f)).objObjPreimageIso (datumCoalg D)

/-- `ρ : Γ(V) ⟶ C ⊗_A A'`. -/
noncomputable abbrev ρ : Γ(D.V.obj.left, ⊤) ⟶ pushout (descAlg hf D).hom f := (descIso hf D).inv.f.right
/-- `ρ⁻¹`. -/
noncomputable abbrev ρi : pushout (descAlg hf D).hom f ⟶ Γ(D.V.obj.left, ⊤) := (descIso hf D).hom.f.right

lemma ρ_ρi : ρ hf D ≫ ρi hf D = 𝟙 _ := by
  have := congrArg (fun φ : datumCoalg D ⟶ datumCoalg D => Under.Hom.right (Comonad.Coalgebra.Hom.f φ))
    (descIso hf D).inv_hom_id
  simp only [Comonad.Coalgebra.comp_f, Under.comp_right, Comonad.Coalgebra.id_f, Under.id_right] at this
  exact this

lemma ρi_ρ : ρi hf D ≫ ρ hf D = 𝟙 _ := by
  have := congrArg (fun φ : (Comonad.comparison (Under.mapPushoutAdj f)).obj (descAlg hf D) ⟶ _ =>
    Under.Hom.right (Comonad.Coalgebra.Hom.f φ)) (descIso hf D).hom_inv_id
  simp only [Comonad.Coalgebra.comp_f, Under.comp_right, Comonad.Coalgebra.id_f, Under.id_right] at this
  exact this

lemma covφ_ρ : covφ D.V.obj.hom ≫ ρ hf D = pushout.inr (descAlg hf D).hom f :=
  Under.w (descIso hf D).inv.f

lemma Tρ_Tρi : ((bc f).map (descIso hf D).inv.f).right ≫ ((bc f).map (descIso hf D).hom.f).right = 𝟙 _ := by
  rw [← Under.comp_right, ← Functor.map_comp, ← Comonad.Coalgebra.comp_f, (descIso hf D).inv_hom_id]
  simp

/-- **The coalgebra compatibility of `ρ`.** -/
lemma ρ_aC : ρ hf D ≫ aC f (descAlg hf D) = aR D ≫ ((bc f).map (descIso hf D).inv.f).right := by
  have := congrArg Under.Hom.right ((descIso hf D).inv.h)
  simp only [Under.comp_right] at this
  exact this.symm

/-- `T(ρ⁻¹)` on rings. -/
noncomputable def TEh : pushout (f ≫ pushout.inr (descAlg hf D).hom f) f ⟶ Pr D :=
  ((bc f).map (descIso hf D).hom.f).right
/-- `T(ρ)` on rings. -/
noncomputable def TEi : Pr D ⟶ pushout (f ≫ pushout.inr (descAlg hf D).hom f) f :=
  ((bc f).map (descIso hf D).inv.f).right

lemma TEi_TEh : TEi hf D ≫ TEh hf D = 𝟙 _ := Tρ_Tρi hf D

lemma inl_TEh : pushout.inl (f ≫ pushout.inr (descAlg hf D).hom f) f ≫ TEh hf D =
    ρi hf D ≫ pushout.inl (f ≫ covφ D.V.obj.hom) f := by
  simp [TEh, ρi, Adjunction.toComonad]
  rfl

lemma inr_TEh : pushout.inr (f ≫ pushout.inr (descAlg hf D).hom f) f ≫ TEh hf D =
    pushout.inr (f ≫ covφ D.V.obj.hom) f := by
  simp [TEh, Adjunction.toComonad]
  rfl

lemma ρ_aC' : ρ hf D ≫ aC f (descAlg hf D) = aR D ≫ TEi hf D := ρ_aC hf D

lemma ρ_surjective : Function.Surjective (ρ hf D).hom := fun y =>
  ⟨(ρi hf D).hom y, by
    have := congrArg (fun φ => φ.hom y) (ρi_ρ hf D)
    simpa using this⟩

lemma ρ_bijective : Function.Bijective (ρ hf D).hom :=
  ⟨fun x y hxy => by
    have := congrArg (ρi hf D).hom hxy
    have h1 := congrArg (fun φ => φ.hom x) (ρ_ρi hf D)
    have h2 := congrArg (fun φ => φ.hom y) (ρ_ρi hf D)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at h1 h2
    rw [← h1, ← h2]; exact this, ρ_surjective hf D⟩

include hf in
/-- **The descended algebra is finite étale over `A`** (codescent along the faithfully flat `f`). -/
theorem descAlg_finite_etale : (descAlg hf D).hom.hom.Finite ∧ (descAlg hf D).hom.hom.Etale := by
  set C := descAlg hf D
  have hinr : pushout.inr C.hom f = covφ D.V.obj.hom ≫ ρ hf D := (covφ_ρ hf D).symm
  have hfin : (pushout.inr C.hom f).hom.Finite := by
    rw [hinr, CommRingCat.hom_comp]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ (ρ_surjective hf D)) (covφ_finite D.V.obj.hom)
  have het : (pushout.inr C.hom f).hom.Etale := by
    rw [hinr, CommRingCat.hom_comp]
    exact RingHom.Etale.stableUnderComposition _ _ (covφ_etale D.V.obj.hom)
      (RingHom.Etale.of_bijective (ρ_bijective hf D))
  let P : CommRingCat.{u} := pushout C.hom f
  let _ : Algebra A A' := f.hom.toAlgebra
  let _ : Algebra A C.right := C.hom.hom.toAlgebra
  let _ : Algebra A' P := (pushout.inr C.hom f).hom.toAlgebra
  let _ : Algebra C.right P := (pushout.inl C.hom f).hom.toAlgebra
  let _ : Algebra A P := (C.hom ≫ pushout.inl C.hom f).hom.toAlgebra
  have : IsScalarTower A C.right P := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A A' P := IsScalarTower.of_algebraMap_eq (fun x => by
    have := congrArg (fun φ => φ.hom x) (pushout.condition (f := C.hom) (g := f))
    exact this)
  have : Algebra.IsPushout A A' C.right P :=
    CommRingCat.isPushout_iff_isPushout.1 (IsPushout.of_hasPushout C.hom f).flip
  have : Algebra.IsPushout A C.right A' P := Algebra.IsPushout.symm inferInstance
  have hff : (algebraMap A A').FaithfullyFlat := hf
  exact ⟨RingHom.Finite.codescendsAlong_faithfullyFlat (R := A) (S := C.right) (R' := A')
      (S' := P) hff hfin,
    RingHom.Etale.codescendsAlong_faithfullyFlat (R := A) (S := C.right) (R' := A')
      (S' := P) hff het⟩

/-- **The descended finite étale scheme over `Spec A`.** -/
noncomputable def descU : FiniteEtaleOver (Spec A) :=
  ⟨Over.mk (Spec.map (descAlg hf D).hom),
    (IsFinite.SpecMap_iff _).2 (descAlg_finite_etale hf D).1,
    HasRingHomProperty.Spec_iff.2 (descAlg_finite_etale hf D).2⟩

/-- `Spec (C ⊗_A A') ≅ Spec C ×_{Spec A} Spec A'`. -/
noncomputable abbrev hPB := isPullback_pushout f (descAlg hf D).hom

/-- The identification of the pulled-back descended object with `V`. -/
noncomputable def descE : pullback (Spec.map (descAlg hf D).hom) (Spec.map f) ≅ D.V.obj.left where
  hom := (hPB hf D).isoPullback.inv ≫ Spec.map (ρ hf D) ≫ D.V.obj.left.isoSpec.inv
  inv := D.V.obj.left.isoSpec.hom ≫ Spec.map (ρi hf D) ≫ (hPB hf D).isoPullback.hom
  hom_inv_id := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp_assoc, ρi_ρ, Spec.map_id, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Spec.map_comp_assoc, ρ_ρi, Spec.map_id, Category.id_comp, Iso.hom_inv_id]

lemma descE_hom_w : (descE hf D).hom ≫ D.V.obj.hom = pullback.snd (Spec.map (descAlg hf D).hom) (Spec.map f) := by
  simp only [descE, Category.assoc, isoSpec_inv_hom]
  rw [← Spec.map_comp, covφ_ρ, IsPullback.isoPullback_inv_snd]

/-- The isomorphism of finite étale objects over `Spec A'`. -/
noncomputable def descV : (pullFE (Spec.map f)).obj (descU hf D) ≅ D.V :=
  ObjectProperty.isoMk _ (Over.isoMk (descE hf D) (descE_hom_w hf D))

/-- **Pointwise compatibility** of the identification with the gluing maps. -/
lemma descE_act {W : Scheme.{u}} (v : W ⟶ pullback (Spec.map (descAlg hf D).hom) (Spec.map f))
    (r : W ⟶ R (Spec.map f)) (h : v ≫ ((pb (Spec.map f)).obj (descU hf D).obj).hom = r ≫ p₁ (Spec.map f)) :
    act D.V.obj D.θ.hom (v ≫ (descE hf D).hom) r (by rw [Category.assoc, descE_hom_w]; exact h) =
      act ((pb (Spec.map f)).obj (descU hf D).obj) (canIso (Spec.map f) (descU hf D).obj).hom v r h ≫
        (descE hf D).hom := by
  rw [act_can]
  have hD := isPullback_pushout f (f ≫ covφ D.V.obj.hom)
  let y := v ≫ (hPB hf D).isoPullback.inv
  have hy_inr : y ≫ Spec.map (pushout.inr (descAlg hf D).hom f) = v ≫ pullback.snd _ _ := by
    simp only [y, Category.assoc, IsPullback.isoPullback_inv_snd]
  have hy_inl : y ≫ Spec.map (pushout.inl (descAlg hf D).hom f) = v ≫ pullback.fst _ _ := by
    simp only [y, Category.assoc, IsPullback.isoPullback_inv_fst]
  have hh : v ≫ pullback.snd (Spec.map (descAlg hf D).hom) (Spec.map f) = r ≫ p₁ (Spec.map f) := h
  have hρc : y ≫ Spec.map (ρ hf D) ≫ Spec.map (covφ D.V.obj.hom) = r ≫ p₁ (Spec.map f) := by
    rw [← Spec.map_comp, covφ_ρ, hy_inr, hh]
  let k : W ⟶ Spec (Pr D) := hD.lift (y ≫ Spec.map (ρ hf D)) (r ≫ p₂ (Spec.map f)) (by
    calc (y ≫ Spec.map (ρ hf D)) ≫ Spec.map (f ≫ covφ D.V.obj.hom)
        = (y ≫ Spec.map (ρ hf D) ≫ Spec.map (covφ D.V.obj.hom)) ≫ Spec.map f := by
          rw [Spec.map_comp]; simp only [Category.assoc]
      _ = (r ≫ p₁ (Spec.map f)) ≫ Spec.map f := by rw [hρc]
      _ = (r ≫ p₂ (Spec.map f)) ≫ Spec.map f := by simp only [Category.assoc, pullback.condition])
  have hk1 : k ≫ Spec.map (pushout.inl (f ≫ covφ D.V.obj.hom) f) = y ≫ Spec.map (ρ hf D) := hD.lift_fst _ _ _
  have hk2 : k ≫ Spec.map (pushout.inr (f ≫ covφ D.V.obj.hom) f) = r ≫ p₂ (Spec.map f) := hD.lift_snd _ _ _
  have hkψ : k ≫ prψ D = act D.V.obj D.θ.hom (v ≫ (descE hf D).hom) r
      (by rw [Category.assoc, descE_hom_w]; exact h) := by
    rw [comp_prψ]
    refine act_congr _ _ ?_ ?_
    · rw [← Category.assoc, hk1]; simp only [y, descE, Category.assoc]
    · refine pullback.hom_ext (f := Spec.map f) (g := Spec.map f) ?_ ?_
      · rw [Category.assoc, prR_p₁, ← Category.assoc, hk1, Category.assoc, hρc]
      · rw [Category.assoc, prR_p₂, hk2]
  rw [← hkψ, ← cancel_mono D.V.obj.left.isoSpec.hom, Category.assoc, ← spec_aR]
  let k' := k ≫ Spec.map (TEh hf D)
  have hkk' : k' ≫ Spec.map (TEi hf D) = k := by
    simp only [k', Category.assoc]; rw [← Spec.map_comp, TEi_TEh, Spec.map_id, Category.comp_id]
  have hk'1 : k' ≫ Spec.map (pushout.inl (f ≫ pushout.inr (descAlg hf D).hom f) f) = y := by
    simp only [k', Category.assoc]
    rw [← Spec.map_comp, inl_TEh, Spec.map_comp, ← Category.assoc, hk1, Category.assoc, ← Spec.map_comp,
      ρi_ρ, Spec.map_id, Category.comp_id]
  have hk'2 : k' ≫ Spec.map (pushout.inr (f ≫ pushout.inr (descAlg hf D).hom f) f) = r ≫ p₂ (Spec.map f) := by
    simp only [k', Category.assoc]
    rw [← Spec.map_comp, inr_TEh, hk2]
  have hk'aC : k' ≫ Spec.map (aC f (descAlg hf D)) =
      pullback.lift (v ≫ pullback.fst _ _) (r ≫ p₂ (Spec.map f)) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hh, Category.assoc, Category.assoc,
          pullback.condition]) ≫ (hPB hf D).isoPullback.inv := by
    refine (hPB hf D).hom_ext ?_ ?_
    · rw [Category.assoc, ← Spec.map_comp, inl_aC, Spec.map_comp, ← Category.assoc, hk'1, hy_inl,
        Category.assoc, IsPullback.isoPullback_inv_fst, pullback.lift_fst]
    · rw [Category.assoc, ← Spec.map_comp, inr_aC, hk'2, Category.assoc, IsPullback.isoPullback_inv_snd,
        pullback.lift_snd]
  rw [← hkk', Category.assoc, ← Spec.map_comp, ← ρ_aC', Spec.map_comp, ← Category.assoc, hk'aC]
  simp only [descE, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- **Effectivity**: the canonical datum of the descended object is isomorphic to `D`. -/
noncomputable def descDatumIso : (finiteEtaleToDescent (Spec.map f)).obj (descU hf D) ≅ D :=
  Datum.isoMk (descV hf D) ((comm_iff_act _ _ _ _).2 (fun v r h => descE_act hf D v r h))

end effective

/-- **Effective faithfully flat descent of finite étale schemes** (E3). -/
theorem finiteEtaleToDescent_essSurj_of_faithfullyFlat (hf : f.hom.FaithfullyFlat) :
    (finiteEtaleToDescent (Spec.map f)).EssSurj :=
  ⟨fun D => ⟨descU hf D, ⟨descDatumIso hf D⟩⟩⟩

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
