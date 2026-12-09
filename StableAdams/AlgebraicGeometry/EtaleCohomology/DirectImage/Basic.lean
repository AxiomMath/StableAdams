/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Direct images on small étale sites

For a morphism of schemes `f : X ⟶ Y`:

* `etPull f : Y.Etale ⥤ X.Etale`, `V ↦ V ×_Y X` (`MorphismProperty.Over.pullback`);
* `etPull f` preserves finite limits (`preservesFiniteLimits_etPull`): it is the restriction of
  the right adjoint `Over.pullback f` to the fully faithful inclusions;
* `etPull f` is cover preserving (`coverPreserving_etPull`): base change of a jointly surjective
  family is jointly surjective;
* hence continuous, and **`directImage f`**: `f_* : Sheaf X_ét A ⥤ Sheaf Y_ét A`, with
  `(f_* F)(V) = F(V ×_Y X)` (`directImage_obj_val_obj`).
-/

noncomputable section

universe v' u' u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

instance hasPullbacksAlong_etale : MorphismProperty.HasPullbacksAlong @Etale f :=
  ⟨fun _ _ => inferInstance⟩

instance isStableUnderBaseChangeAlong_etale : MorphismProperty.IsStableUnderBaseChangeAlong @Etale f :=
  ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩

/-- **Base change of étale schemes** `V ↦ V ×_Y X`. -/
abbrev etPull : Y.Etale ⥤ X.Etale :=
  MorphismProperty.Over.pullback @Etale ⊤ f

instance preservesFiniteLimits_etPull : PreservesFiniteLimits (etPull f) := by
  have h1 : PreservesFiniteLimits (etPull f ⋙ Scheme.Etale.forget X) := by
    have e : etPull f ⋙ Scheme.Etale.forget X =
        Scheme.Etale.forget Y ⋙ CategoryTheory.Over.pullback f := rfl
    rw [e]
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (etPull f) (Scheme.Etale.forget X)

instance representablyFlat_etPull : RepresentablyFlat (etPull f) :=
  flat_of_preservesFiniteLimits _

/-- A sieve, presented by all of its arrows. -/
lemma sieve_eq_ofArrows {C : Type*} [Category C] {V : C} (R : Sieve V) :
    R = Sieve.ofArrows (fun p : Σ Z : C, {g : Z ⟶ V // R g} => p.1) (fun p => p.2.1) := by
  apply le_antisymm
  · intro Z g hg
    exact Sieve.ofArrows_mk _ _ (⟨Z, g, hg⟩ : Σ Z : C, {g : Z ⟶ V // R g})
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨p⟩
    exact p.2.2

/-- **Base change preserves étale covers.** -/
theorem coverPreserving_etPull :
    CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology (etPull f) where
  cover_preserve {V} R hR := by
    rw [sieve_eq_ofArrows R, Scheme.ofArrows_mem_smallEtaleTopology_iff] at hR
    let ι := Σ Z : Y.Etale, {g : Z ⟶ V // R g}
    have hsub : Sieve.ofArrows (fun p : ι => (etPull f).obj p.1) (fun p => (etPull f).map p.2.1) ≤
        R.functorPushforward (etPull f) := by
      rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨p⟩
      exact ⟨p.1, p.2.1, 𝟙 _, p.2.2, (Category.id_comp _).symm⟩
    refine X.smallEtaleTopology.superset_covering hsub ?_
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    let v := pullback.fst V.hom f z
    have hv : v ∈ ⋃ p : ι, Set.range p.2.1.left := by rw [hR]; trivial
    obtain ⟨p, w, hw⟩ := Set.mem_iUnion.1 hv
    have e₁ : p.1.hom ≫ 𝟙 Y = p.2.1.left ≫ V.hom :=
      (Category.comp_id _).trans (MorphismProperty.Over.w p.2.1).symm
    have e₂ : f ≫ 𝟙 Y = 𝟙 X ≫ f := by rw [Category.comp_id, Category.id_comp]
    have hmap : ((etPull f).map p.2.1).left =
        pullback.map p.1.hom f V.hom f p.2.1.left (𝟙 X) (𝟙 Y) e₁ e₂ := by
      apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.lift _ _ _ ≫ pullback.fst _ _
        exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · change pullback.lift _ _ _ ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _
        exact (pullback.lift_snd _ _ _).trans ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
    have : Mono (𝟙 Y) := inferInstance
    have hr := Scheme.Pullback.range_map p.1.hom f V.hom f p.2.1.left (𝟙 X) (𝟙 Y) e₁ e₂
    have hz : z ∈ Set.range (pullback.map p.1.hom f V.hom f p.2.1.left (𝟙 X) (𝟙 Y) e₁ e₂) := by
      rw [hr]
      exact ⟨⟨w, hw⟩, ⟨pullback.snd V.hom f z, by simp⟩⟩
    obtain ⟨t, ht⟩ := hz
    exact ⟨p, t, (congrArg (fun φ : ((etPull f).obj p.1).left ⟶ ((etPull f).obj V).left => φ t) hmap).trans ht⟩

instance isContinuous_etPull :
    (etPull f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_etPull f)

variable (A : Type u') [Category.{v'} A]

/-- **The direct image** `f_* : Sheaf X_ét A ⥤ Sheaf Y_ét A`. -/
abbrev directImage : Sheaf X.smallEtaleTopology A ⥤ Sheaf Y.smallEtaleTopology A :=
  (etPull f).sheafPushforwardContinuous A Y.smallEtaleTopology X.smallEtaleTopology

lemma directImage_obj_val_obj (F : Sheaf X.smallEtaleTopology A) (V : Y.Etale) :
    ((directImage f A).obj F).obj.obj (op V) = F.obj.obj (op ((etPull f).obj V)) := rfl

end Constructible

end StableAdams.EtaleHomotopyType
