module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Extensive.MonoSigmaDesc
import StableAdams.CategoryTheory.Extensive.SplitPointed.Smash
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pullbacks along finite coproducts: descent and pure-point extensionality
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

section

variable {ι : Type} [Finite ι] {S G : C} {X : ι → C} (σ : ∐ X ⟶ S) (g : G ⟶ S)

/-- The piece inclusion `X_a ×_S G ⟶ (∐ X) ×_S G`. -/
noncomputable def sigmaPieceL (a : ι) : pullback (Sigma.ι X a ≫ σ) g ⟶ pullback σ g :=
  pullback.map _ _ _ _ (Sigma.ι X a) (𝟙 G) (𝟙 S) (by rw [Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])

/-- Pullback distributes over finite coproducts on the left. -/
noncomputable def sigmaPullbackLIsColimit :
    IsColimit (Cofan.mk (pullback σ g) (sigmaPieceL σ g)) :=
  ((FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct X)).nonempty_isColimit_of_isPullback_right
    (fun a => Sigma.ι X a ≫ σ) σ g (fun a => pullback.fst _ _) (fun a => pullback.snd _ _)
    (fun _ => IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback σ g) _ (Iso.refl _)
    (fun _ => rfl) (fun a => by
      change sigmaPieceL σ g a ≫ 𝟙 _ ≫ pullback.fst σ g = _
      rw [Category.id_comp, sigmaPieceL, pbMap_fst]; rfl)
    (fun a => by
      change sigmaPieceL σ g a ≫ 𝟙 _ ≫ pullback.snd σ g = _
      rw [Category.id_comp, sigmaPieceL, pbMap_snd, Category.comp_id])).some

/-- Descent along the left pieces. -/
noncomputable def sigmaDescL {W : C} (h : ∀ a, pullback (Sigma.ι X a ≫ σ) g ⟶ W) :
    pullback σ g ⟶ W :=
  (sigmaPullbackLIsColimit σ g).desc (Cofan.mk W h)

lemma sigmaPieceL_descL {W : C} (h : ∀ a, pullback (Sigma.ι X a ≫ σ) g ⟶ W) (a : ι) :
    sigmaPieceL σ g a ≫ sigmaDescL σ g h = h a :=
  (sigmaPullbackLIsColimit σ g).fac (Cofan.mk W h) ⟨a⟩

lemma sigmaL_hom_ext {W : C} {u w : pullback σ g ⟶ W}
    (h : ∀ a, sigmaPieceL σ g a ≫ u = sigmaPieceL σ g a ≫ w) : u = w :=
  Cofan.IsColimit.hom_ext (sigmaPullbackLIsColimit σ g) _ _ h

end

section

variable {ι : Type} [Finite ι] {S G : C} {X : ι → C} (g : G ⟶ S) (σ : ∐ X ⟶ S)

/-- The piece inclusion `G ×_S X_a ⟶ G ×_S (∐ X)`. -/
noncomputable def sigmaPieceR (a : ι) : pullback g (Sigma.ι X a ≫ σ) ⟶ pullback g σ :=
  pullback.map _ _ _ _ (𝟙 G) (Sigma.ι X a) (𝟙 S) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id])

/-- Pullback distributes over finite coproducts on the right. -/
noncomputable def sigmaPullbackRIsColimit :
    IsColimit (Cofan.mk (pullback g σ) (sigmaPieceR g σ)) :=
  ((FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct X)).nonempty_isColimit_of_isPullback_left
    (fun a => Sigma.ι X a ≫ σ) σ g (fun a => pullback.fst _ _) (fun a => pullback.snd _ _)
    (fun _ => IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback g σ) _ (Iso.refl _)
    (fun _ => rfl) (fun a => by
      change sigmaPieceR g σ a ≫ 𝟙 _ ≫ pullback.fst g σ = _
      rw [Category.id_comp, sigmaPieceR, pbMap_fst, Category.comp_id])
    (fun a => by
      change sigmaPieceR g σ a ≫ 𝟙 _ ≫ pullback.snd g σ = _
      rw [Category.id_comp, sigmaPieceR, pbMap_snd]; rfl)).some

/-- Descent along the right pieces. -/
noncomputable def sigmaDescR {W : C} (h : ∀ a, pullback g (Sigma.ι X a ≫ σ) ⟶ W) :
    pullback g σ ⟶ W :=
  (sigmaPullbackRIsColimit g σ).desc (Cofan.mk W h)

lemma sigmaPieceR_descR {W : C} (h : ∀ a, pullback g (Sigma.ι X a ≫ σ) ⟶ W) (a : ι) :
    sigmaPieceR g σ a ≫ sigmaDescR g σ h = h a :=
  (sigmaPullbackRIsColimit g σ).fac (Cofan.mk W h) ⟨a⟩

lemma sigmaR_hom_ext {W : C} {u w : pullback g σ ⟶ W}
    (h : ∀ a, sigmaPieceR g σ a ≫ u = sigmaPieceR g σ a ≫ w) : u = w :=
  Cofan.IsColimit.hom_ext (sigmaPullbackRIsColimit g σ) _ _ h

end

/-- Maps out of `T` agree if they agree on every piece of a map `T ⟶ ∐ X`. -/
lemma hom_ext_sigma {ι : Type} [Finite ι] {T W : C} {X : ι → C} (a : T ⟶ ∐ X) {u w : T ⟶ W}
    (h : ∀ (i : ι) {P : C} (p : P ⟶ T) (x : P ⟶ X i), p ≫ a = x ≫ Sigma.ι X i → p ≫ u = p ≫ w) :
    u = w := by
  have := isIso_sigmaDesc_pullbackFst a
  exact hom_ext_of_isIso_sigmaDesc (fun i => pullback.fst a (Sigma.ι X i))
    (fun i => h i _ (pullback.snd _ _) pullback.condition)

end StableAdams.AlgebraicPermutativeCategories
