module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.NilpotentThickening
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Etale.AdicCompleteBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite étale algebras and finite étale schemes over an affine base

* `specFE R : (CommAlgCat.FiniteEtale R)ᵒᵖ ⥤ FiniteEtaleOver (Spec R)`, `A ↦ Spec A` (over `Spec R`), is an equivalence
  (fully faithful by Spec, essentially surjective by `covφ`/`isoSpec`);
* `specFEBaseChange R S : (baseChange R S).op ⋙ specFE S ≅ specFE R ⋙ pullFE (Spec (R → S))`, from the Spec pullback
  square of the tensor-product pushout;
* **`pullFE_isEquivalence_of_baseChange`**: an equivalence on algebras gives an equivalence `pullFE`;
* **`pullFE_iQ_isEquivalence_of_isAdicComplete`** (E4 for schemes): for `T` Noetherian and `I`-adically complete,
  `pullFE (Spec (T → T ⧸ I))` is an equivalence.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry TensorProduct CommAlgCat

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

variable (R : Type u) [CommRing R]

/-- The structure morphism `Spec A ⟶ Spec R` of a finite étale `R`-algebra. -/
noncomputable abbrev specHom (A : FiniteEtale.{u} R) : Spec (.of A) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

lemma finEt_specHom (A : FiniteEtale.{u} R) : finEt (Spec (.of R)) (Over.mk (specHom R A)) :=
  ⟨(IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance),
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)⟩

/-- **`Spec` of finite étale algebras.** -/
@[simps! obj_obj map_hom]
noncomputable def specFE : (FiniteEtale.{u} R)ᵒᵖ ⥤ FiniteEtaleOver (Spec (.of R)) where
  obj A := ⟨Over.mk (specHom R A.unop), finEt_specHom R A.unop⟩
  map {A B} φ := ObjectProperty.homMk (Over.homMk (Spec.map (CommRingCat.ofHom φ.unop.hom.hom.toRingHom)) (by
    dsimp
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact φ.unop.hom.hom.commutes x))
  map_id A := by
    ext : 2
    dsimp
    rw [← Spec.map_id]
  map_comp φ ψ := by
    ext : 2
    dsimp
    rw [← Spec.map_comp]; rfl

instance specFE_faithful : (specFE R).Faithful where
  map_injective {A B} φ ψ h := by
    have h1 : Spec.map (CommRingCat.ofHom φ.unop.hom.hom.toRingHom) =
        Spec.map (CommRingCat.ofHom ψ.unop.hom.hom.toRingHom) :=
      congrArg (fun χ => χ.hom.left) h
    have h2 := Spec.map_injective h1
    apply Quiver.Hom.unop_inj
    ext x
    exact congrArg (fun χ => χ.hom x) h2

instance specFE_full : (specFE R).Full where
  map_surjective {A B} ψ := by
    let g : CommRingCat.of B.unop ⟶ CommRingCat.of A.unop := Spec.preimage ψ.hom.left
    have hg : Spec.map g = ψ.hom.left := Spec.map_preimage _
    have hw : CommRingCat.ofHom (algebraMap R B.unop) ≫ g = CommRingCat.ofHom (algebraMap R A.unop) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hg]
      exact Over.w ψ.hom
    let g' : B.unop.obj →ₐ[R] A.unop.obj :=
      { g.hom with commutes' := fun r => congrArg (fun χ => χ.hom r) hw }
    refine ⟨(FiniteEtale.ofHom g').op, ?_⟩
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    exact hg

instance specFE_essSurj : (specFE R).EssSurj where
  mem_essImage V := by
    have : IsAffine V.obj.left := isAffine_of_isAffineHom V.obj.hom
    let _ : Algebra R Γ(V.obj.left, ⊤) := (covφ V.obj.hom).hom.toAlgebra
    have : Module.Finite R Γ(V.obj.left, ⊤) := covφ_finite V.obj.hom
    have : Algebra.Etale R Γ(V.obj.left, ⊤) := covφ_etale V.obj.hom
    refine ⟨Opposite.op (FiniteEtale.of R Γ(V.obj.left, ⊤)), ⟨ObjectProperty.isoMk _
      (Over.isoMk V.obj.left.isoSpec.symm ?_)⟩⟩
    change V.obj.left.isoSpec.inv ≫ V.obj.hom = Spec.map (covφ V.obj.hom)
    rw [Iso.inv_comp_eq, isoSpec_hom_covφ]

instance specFE_isEquivalence : (specFE R).IsEquivalence where

section baseChange

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The base-change map `Spec S ⟶ Spec R`. -/
noncomputable abbrev specBC : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))

lemma isPullback_baseChange (A : FiniteEtale.{u} R) :
    IsPullback (Spec.map (CommRingCat.ofHom (S := S ⊗[R] A) Algebra.TensorProduct.includeRight.toRingHom))
      (Spec.map (CommRingCat.ofHom (S := S ⊗[R] A) Algebra.TensorProduct.includeLeftRingHom))
      (specHom R A) (specBC R S) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S A)).flip

/-- The component `Spec (S ⊗[R] A) ≅ Spec A ×_{Spec R} Spec S` over `Spec S`. -/
noncomputable def specFEBaseChangeApp (A : FiniteEtale.{u} R) :
    (specFE S).obj (Opposite.op ((FiniteEtale.baseChange.{u, u} R S).obj A)) ≅
      (pullFE (specBC R S)).obj ((specFE R).obj (Opposite.op A)) :=
  ObjectProperty.isoMk _ (Over.isoMk (isPullback_baseChange R S A).isoPullback (by
    change (isPullback_baseChange R S A).isoPullback.hom ≫ pullback.snd _ _ = _
    rw [IsPullback.isoPullback_hom_snd]; rfl))

/-- **Base change of finite étale algebras is `pullFE` of the Spec map.** -/
noncomputable def specFEBaseChange :
    (FiniteEtale.baseChange.{u, u} R S).op ⋙ specFE S ≅ specFE R ⋙ pullFE (specBC R S) :=
  NatIso.ofComponents (fun A => specFEBaseChangeApp R S A.unop) (fun {A B} φ => by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    change Spec.map _ ≫ (isPullback_baseChange R S B.unop).isoPullback.hom =
      (isPullback_baseChange R S A.unop).isoPullback.hom ≫ pullback.lift (pullback.fst _ _ ≫ _) (pullback.snd _ _) _
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc, pullback.lift_fst,
        ← Category.assoc, IsPullback.isoPullback_hom_fst]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      all_goals (ext x; simp)
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      all_goals (ext x; simp))

/-- **An equivalence of finite étale algebras gives an equivalence `pullFE`.** -/
theorem pullFE_isEquivalence_of_baseChange [(FiniteEtale.baseChange.{u, u} R S).IsEquivalence] :
    (pullFE (specBC R S)).IsEquivalence := by
  have : ((FiniteEtale.baseChange.{u, u} R S).op ⋙ specFE S).IsEquivalence := inferInstance
  have : (specFE R ⋙ pullFE (specBC R S)).IsEquivalence :=
    Functor.isEquivalence_of_iso (specFEBaseChange R S)
  exact Functor.isEquivalence_of_comp_left (specFE R) _

end baseChange

/-- **E4 for schemes**: along a complete Noetherian pair, finite étale schemes are those of the closed fibre. -/
theorem pullFE_iQ_isEquivalence_of_isAdicComplete {T : Type u} [CommRing T] [IsNoetherianRing T]
    (I : Ideal T) [IsAdicComplete I T] : (pullFE (iQ I)).IsEquivalence := by
  have := baseChange_isEquivalence_of_isAdicComplete I
  exact pullFE_isEquivalence_of_baseChange T (T ⧸ I)

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
