/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Stalk
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Restriction along étale morphisms

For an étale morphism `j : U ⟶ X` (for instance an open immersion):

* `etMap j : U.Etale ⥤ X.Etale`, `(V → U) ↦ (V → U → X)`;
* `etAdj j : etMap j ⊣ etPull j` (Mathlib's `MorphismProperty.Over.mapPullbackAdj`);
* `etMap j` is cover preserving (`coverPreserving_etMap`), compatible preserving
  (`compatiblePreserving_etMap`), hence continuous, and cocontinuous by the adjunction;
* **`restrict j A`** `= j^* : Sheaf X_ét A ⥤ Sheaf U_ét A`, `(j^* F)(V) = F(V → X)`;
* **`restrictAdj j A : j^* ⊣ j_*`** with `j_* = directImage j`. In particular `directImage j` is a
  right adjoint for every coefficient category `A` (`isRightAdjoint_directImage`), and the abstract
  inverse image is `j^*` (`sheafPullbackIsoRestrict`);
* **`restrictStalkIso`**: `(j^* F)_ū ≅ F_{j ∘ ū}`, naturally in `F`, for every geometric point
  `ū` of `U`.
-/

noncomputable section

universe w v' u' u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

instance isStableUnderComposition_etale : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
  ⟨fun f g hf hg => by have := hf; have := hg; exact (inferInstance : Etale (f ≫ g))⟩

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- **Composition with an étale morphism** `U.Etale ⥤ X.Etale`. -/
abbrev etMap : U.Etale ⥤ X.Etale :=
  MorphismProperty.Over.map (P := @Etale.{u}) ⊤ (f := j) ‹Etale j›

/-- `etMap j ⊣ etPull j`. -/
def etAdj : etMap j ⊣ etPull j :=
  MorphismProperty.Over.mapPullbackAdj @Etale.{u} ⊤ j ‹Etale j› trivial

/-- **Composition with `j` preserves étale covers.** -/
theorem coverPreserving_etMap :
    CoverPreserving U.smallEtaleTopology X.smallEtaleTopology (etMap j) where
  cover_preserve {V} R hR := by
    rw [sieve_eq_ofArrows R, Scheme.ofArrows_mem_smallEtaleTopology_iff] at hR
    let ι := Σ Z : U.Etale, {g : Z ⟶ V // R g}
    have hsub : Sieve.ofArrows (fun p : ι => (etMap j).obj p.1) (fun p => (etMap j).map p.2.1) ≤
        R.functorPushforward (etMap j) := by
      rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨p⟩
      exact ⟨p.1, p.2.1, 𝟙 _, p.2.2, (Category.id_comp _).symm⟩
    refine X.smallEtaleTopology.superset_covering hsub ?_
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact hR

/-- **Composition with `j` is compatible preserving**: a span over `j`-images descends to `U`. -/
theorem compatiblePreserving_etMap : CompatiblePreserving.{w} X.smallEtaleTopology (etMap j) where
  compatible {F Z _ x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h} := by
    have hl : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left :=
      congrArg (fun φ : W ⟶ (etMap j).obj Z => φ.left) h
    have hf₁ : Etale f₁.left := inferInstance
    let W' : U.Etale := MorphismProperty.Over.mk ⊤ (f₁.left ≫ Y₁.hom)
      (MorphismProperty.comp_mem @Etale.{u} f₁.left Y₁.hom hf₁ Y₁.prop)
    have h₂ : f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom := by
      have e₁ := MorphismProperty.Over.w g₁
      have e₂ := MorphismProperty.Over.w g₂
      exact (congrArg (f₂.left ≫ ·) e₂.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Z.hom) hl.symm).trans ((Category.assoc _ _ _).trans
          (congrArg (f₁.left ≫ ·) e₁))))
    let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left rfl
    let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left h₂
    have hW : f₁.left ≫ Y₁.hom ≫ j = W.hom := MorphismProperty.Over.w f₁
    let e : (etMap j).obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _)
      ((Category.id_comp _).trans (hW.symm.trans (Category.assoc _ _ _).symm))
    have hc := hx g₁' g₂' hg₁ hg₂ (MorphismProperty.Over.Hom.ext hl)
    have k₁ : f₁ = e.inv ≫ (etMap j).map g₁' := MorphismProperty.Over.Hom.ext
      (Category.id_comp _).symm
    have k₂ : f₂ = e.inv ≫ (etMap j).map g₂' := MorphismProperty.Over.Hom.ext
      (Category.id_comp _).symm
    rw [k₁, k₂, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, types_comp_apply,
      types_comp_apply]
    exact congrArg (F.obj.map e.inv.op) hc

instance isContinuous_etMap :
    (etMap j).IsContinuous U.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_etMap j) (coverPreserving_etMap j)

instance isCocontinuous_etMap :
    (etMap j).IsCocontinuous U.smallEtaleTopology X.smallEtaleTopology :=
  (Adjunction.isCocontinuous_iff_coverPreserving U.smallEtaleTopology X.smallEtaleTopology
    (etAdj j)).2 (coverPreserving_etPull j)

variable (A : Type u') [Category.{v'} A]

/-- **Restriction** `j^* : Sheaf X_ét A ⥤ Sheaf U_ét A`. -/
abbrev restrict : Sheaf X.smallEtaleTopology A ⥤ Sheaf U.smallEtaleTopology A :=
  (etMap j).sheafPushforwardContinuous A U.smallEtaleTopology X.smallEtaleTopology

lemma restrict_obj_val_obj (F : Sheaf X.smallEtaleTopology A) (V : U.Etale) :
    ((restrict j A).obj F).obj.obj (op V) = F.obj.obj (op ((etMap j).obj V)) := rfl

/-- **`j^* ⊣ j_*`** for étale `j`. -/
def restrictAdj : restrict j A ⊣ directImage j A :=
  (etAdj j).sheafPushforwardContinuous (E := A) U.smallEtaleTopology X.smallEtaleTopology

instance isRightAdjoint_directImage : (directImage j A).IsRightAdjoint :=
  (restrictAdj j A).isRightAdjoint

/-- The abstract inverse image along `j` is the restriction. -/
def sheafPullbackIsoRestrict :
    (etPull j).sheafPullback A X.smallEtaleTopology U.smallEtaleTopology ≅ restrict j A :=
  Adjunction.leftAdjointUniq
    ((etPull j).sheafAdjunctionContinuous A X.smallEtaleTopology U.smallEtaleTopology)
    (restrictAdj j A)

/-- **Stalks of the restriction**: `(j^* F)_ū ≅ F_{j ∘ ū}`, naturally in `F`. -/
def restrictStalkIso [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ub : Spec (.of Ω) ⟶ U) :
    (X.pointSmallEtale (ub ≫ j)).sheafFiber (A := A) ≅
      restrict j A ⋙ (U.pointSmallEtale ub).sheafFiber :=
  pullbackStalkIso j ub A ≪≫ Functor.isoWhiskerRight (sheafPullbackIsoRestrict j A) _

end Constructible

end StableAdams.EtaleHomotopyType
