module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Split pointed smash products

Over a base `B` in a finitary extensive category with pullbacks (e.g. schemes), the split pointed
objects `X = B ⨿ X'` and `Y = B ⨿ Y'` have smash `B ⨿ (X' ×_B Y')`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

omit [FinitaryExtensive C] in
@[reassoc (attr := simp)]
lemma pbMap_fst {X Y Z X' Y' Z' : C} (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z') (e₁ : f ≫ i₃ = i₁ ≫ f') (e₂ : g ≫ i₃ = i₂ ≫ g') :
    pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂ ≫ pullback.fst f' g' = pullback.fst f g ≫ i₁ :=
  pullback.lift_fst _ _ _

omit [FinitaryExtensive C] in
@[reassoc (attr := simp)]
lemma pbMap_snd {X Y Z X' Y' Z' : C} (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : Z ⟶ Z') (e₁ : f ≫ i₃ = i₁ ≫ f') (e₂ : g ≫ i₃ = i₂ ≫ g') :
    pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂ ≫ pullback.snd f' g' = pullback.snd f g ≫ i₂ :=
  pullback.lift_snd _ _ _

section distrib

variable {B W₁ W₂ : C} (s : W₁ ⨿ W₂ ⟶ B)

/-- `W₁ ×_B Q ⟶ (W₁ ⨿ W₂) ×_B Q`. -/
noncomputable def pbL₁ {Q : C} (g : Q ⟶ B) : pullback (coprod.inl ≫ s) g ⟶ pullback s g :=
  pullback.map _ _ _ _ coprod.inl (𝟙 Q) (𝟙 B) (by simp) (by simp)

/-- `W₂ ×_B Q ⟶ (W₁ ⨿ W₂) ×_B Q`. -/
noncomputable def pbL₂ {Q : C} (g : Q ⟶ B) : pullback (coprod.inr ≫ s) g ⟶ pullback s g :=
  pullback.map _ _ _ _ coprod.inr (𝟙 Q) (𝟙 B) (by simp) (by simp)

/-- `P ×_B W₁ ⟶ P ×_B (W₁ ⨿ W₂)`. -/
noncomputable def pbR₁ {P : C} (f : P ⟶ B) : pullback f (coprod.inl ≫ s) ⟶ pullback f s :=
  pullback.map _ _ _ _ (𝟙 P) coprod.inl (𝟙 B) (by simp) (by simp)

/-- `P ×_B W₂ ⟶ P ×_B (W₁ ⨿ W₂)`. -/
noncomputable def pbR₂ {P : C} (f : P ⟶ B) : pullback f (coprod.inr ≫ s) ⟶ pullback f s :=
  pullback.map _ _ _ _ (𝟙 P) coprod.inr (𝟙 B) (by simp) (by simp)

@[reassoc (attr := simp)] lemma pbL₁_fst {Q : C} (g : Q ⟶ B) :
    pbL₁ s g ≫ pullback.fst s g = pullback.fst _ _ ≫ coprod.inl := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma pbL₁_snd {Q : C} (g : Q ⟶ B) :
    pbL₁ s g ≫ pullback.snd s g = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
@[reassoc (attr := simp)] lemma pbL₂_fst {Q : C} (g : Q ⟶ B) :
    pbL₂ s g ≫ pullback.fst s g = pullback.fst _ _ ≫ coprod.inr := pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma pbL₂_snd {Q : C} (g : Q ⟶ B) :
    pbL₂ s g ≫ pullback.snd s g = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
@[reassoc (attr := simp)] lemma pbR₁_fst {P : C} (f : P ⟶ B) :
    pbR₁ s f ≫ pullback.fst f s = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)
@[reassoc (attr := simp)] lemma pbR₁_snd {P : C} (f : P ⟶ B) :
    pbR₁ s f ≫ pullback.snd f s = pullback.snd _ _ ≫ coprod.inl := pullback.lift_snd _ _ _
@[reassoc (attr := simp)] lemma pbR₂_fst {P : C} (f : P ⟶ B) :
    pbR₂ s f ≫ pullback.fst f s = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)
@[reassoc (attr := simp)] lemma pbR₂_snd {P : C} (f : P ⟶ B) :
    pbR₂ s f ≫ pullback.snd f s = pullback.snd _ _ ≫ coprod.inr := pullback.lift_snd _ _ _

lemma isPullback_pbL₁ {Q : C} (g : Q ⟶ B) :
    IsPullback (pbL₁ s g) (pullback.fst _ _) (pullback.fst s g) coprod.inl := by
  refine IsPullback.of_right (h₁₂ := pullback.snd s g) (v₁₃ := g) (h₂₂ := s) ?_ (by simp)
    (IsPullback.of_hasPullback s g).flip
  rw [show pbL₁ s g ≫ pullback.snd s g = pullback.snd _ _ by simp]
  exact (IsPullback.of_hasPullback _ g).flip

lemma isPullback_pbL₂ {Q : C} (g : Q ⟶ B) :
    IsPullback (pbL₂ s g) (pullback.fst _ _) (pullback.fst s g) coprod.inr := by
  refine IsPullback.of_right (h₁₂ := pullback.snd s g) (v₁₃ := g) (h₂₂ := s) ?_ (by simp)
    (IsPullback.of_hasPullback s g).flip
  rw [show pbL₂ s g ≫ pullback.snd s g = pullback.snd _ _ by simp]
  exact (IsPullback.of_hasPullback _ g).flip

lemma isPullback_pbR₁ {P : C} (f : P ⟶ B) :
    IsPullback (pbR₁ s f) (pullback.snd _ _) (pullback.snd f s) coprod.inl := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f s) (v₁₃ := f) (h₂₂ := s) ?_ (by simp)
    (IsPullback.of_hasPullback f s)
  rw [show pbR₁ s f ≫ pullback.fst f s = pullback.fst _ _ by simp]
  exact IsPullback.of_hasPullback f _

lemma isPullback_pbR₂ {P : C} (f : P ⟶ B) :
    IsPullback (pbR₂ s f) (pullback.snd _ _) (pullback.snd f s) coprod.inr := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f s) (v₁₃ := f) (h₂₂ := s) ?_ (by simp)
    (IsPullback.of_hasPullback f s)
  rw [show pbR₂ s f ≫ pullback.fst f s = pullback.fst _ _ by simp]
  exact IsPullback.of_hasPullback f _

/-- Pullback distributes over the left coproduct. -/
noncomputable def pbLIsColimit {Q : C} (g : Q ⟶ B) :
    IsColimit (BinaryCofan.mk (pbL₁ s g) (pbL₂ s g)) :=
  (((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod W₁ W₂)))
    (BinaryCofan.mk (pbL₁ s g) (pbL₂ s g)) (pullback.fst _ _) (pullback.fst _ _)
    (pullback.fst s g) (pbL₁_fst s g).symm (pbL₂_fst s g).symm |>.mpr ⟨isPullback_pbL₁ s g, isPullback_pbL₂ s g⟩).some

/-- Pullback distributes over the right coproduct. -/
noncomputable def pbRIsColimit {P : C} (f : P ⟶ B) :
    IsColimit (BinaryCofan.mk (pbR₁ s f) (pbR₂ s f)) :=
  (((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod W₁ W₂)))
    (BinaryCofan.mk (pbR₁ s f) (pbR₂ s f)) (pullback.snd _ _) (pullback.snd _ _)
    (pullback.snd f s) (pbR₁_snd s f).symm (pbR₂_snd s f).symm |>.mpr ⟨isPullback_pbR₁ s f, isPullback_pbR₂ s f⟩).some

end distrib

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

section smash

variable {B X' Y' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B)

/-- The structure map of the split object `B ⨿ X'`. -/
noncomputable def splitStr {X' : C} (pX : X' ⟶ B) : B ⨿ X' ⟶ B := coprod.desc (𝟙 B) pX

omit [HasPullbacks C] in
@[reassoc (attr := simp)] lemma inl_splitStr {X' : C} (pX : X' ⟶ B) :
    coprod.inl ≫ splitStr pX = 𝟙 B := coprod.inl_desc _ _

omit [HasPullbacks C] in
@[reassoc (attr := simp)] lemma inr_splitStr {X' : C} (pX : X' ⟶ B) :
    coprod.inr ≫ splitStr pX = pX := coprod.inr_desc _ _

/-- The fiber product `X ×_B Y` of split objects. -/
noncomputable abbrev splitProd : C := pullback (splitStr pX) (splitStr pY)

/-- The represented smash `B ⨿ (X' ×_B Y')`. -/
noncomputable abbrev splitSmash : C := B ⨿ pullback pX pY

/-- The structure map `X ×_B Y ⟶ B`. -/
noncomputable abbrev prodToBase : splitProd pX pY ⟶ B := pullback.fst _ _ ≫ splitStr pX

/-- The identification `(X' ⨿-summand) ×_B (Y' ⨿-summand) ⟶ X' ×_B Y'`. -/
noncomputable def pieceMap :
    pullback (coprod.inr ≫ splitStr pX) (coprod.inr ≫ splitStr pY) ⟶ pullback pX pY :=
  pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 B) (by simp) (by simp)

/-- Its inverse. -/
noncomputable def pieceMapInv :
    pullback pX pY ⟶ pullback (coprod.inr ≫ splitStr pX) (coprod.inr ≫ splitStr pY) :=
  pullback.map _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 B) (by simp) (by simp)

lemma pieceMapInv_pieceMap : pieceMapInv pX pY ≫ pieceMap pX pY = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [pieceMap, pieceMapInv]

/-- The inclusion `X' ×_B Y' ⟶ X ×_B Y` of the non-basepoint product summand. -/
noncomputable def smashSec : pullback pX pY ⟶ splitProd pX pY :=
  pullback.map _ _ _ _ coprod.inr coprod.inr (𝟙 B) (by simp) (by simp)

/-- The restriction of the quotient map to `X' ×_B Y`. -/
noncomputable def smashQInner :
    pullback (coprod.inr ≫ splitStr pX) (splitStr pY) ⟶ splitSmash pX pY :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (splitStr pY) (coprod.inr ≫ splitStr pX))
    (pbR₁ (splitStr pY) (coprod.inr ≫ splitStr pX) ≫ pbL₂ (splitStr pX) (splitStr pY) ≫
      prodToBase pX pY ≫ coprod.inl)
    (pieceMap pX pY ≫ coprod.inr)).1

/-- The smash quotient map `q : X ×_B Y ⟶ B ⨿ (X' ×_B Y')`. -/
noncomputable def smashQ : splitProd pX pY ⟶ splitSmash pX pY :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (splitStr pX) (splitStr pY))
    (pbL₁ (splitStr pX) (splitStr pY) ≫ prodToBase pX pY ≫ coprod.inl) (smashQInner pX pY)).1

lemma pbL₁_smashQ : pbL₁ (splitStr pX) (splitStr pY) ≫ smashQ pX pY =
    pbL₁ (splitStr pX) (splitStr pY) ≫ prodToBase pX pY ≫ coprod.inl :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (splitStr pX) (splitStr pY)) _ _).2.1

lemma pbL₂_smashQ : pbL₂ (splitStr pX) (splitStr pY) ≫ smashQ pX pY = smashQInner pX pY :=
  (BinaryCofan.IsColimit.desc' (pbLIsColimit (splitStr pX) (splitStr pY)) _ _).2.2

lemma pbR₁_smashQInner : pbR₁ (splitStr pY) (coprod.inr ≫ splitStr pX) ≫ smashQInner pX pY =
    pbR₁ (splitStr pY) (coprod.inr ≫ splitStr pX) ≫ pbL₂ (splitStr pX) (splitStr pY) ≫
      prodToBase pX pY ≫ coprod.inl :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (splitStr pY) (coprod.inr ≫ splitStr pX)) _ _).2.1

lemma pbR₂_smashQInner : pbR₂ (splitStr pY) (coprod.inr ≫ splitStr pX) ≫ smashQInner pX pY =
    pieceMap pX pY ≫ coprod.inr :=
  (BinaryCofan.IsColimit.desc' (pbRIsColimit (splitStr pY) (coprod.inr ≫ splitStr pX)) _ _).2.2

lemma comm_pbL₁_pbR₁ :
    pbL₁ (splitStr pX) (coprod.inl ≫ splitStr pY) ≫ pbR₁ (splitStr pY) (splitStr pX) =
      pbR₁ (splitStr pY) (coprod.inl ≫ splitStr pX) ≫ pbL₁ (splitStr pX) (splitStr pY) := by
  apply pullback.hom_ext <;> simp

lemma comm_pbL₂_pbR₁ :
    pbL₂ (splitStr pX) (coprod.inl ≫ splitStr pY) ≫ pbR₁ (splitStr pY) (splitStr pX) =
      pbR₁ (splitStr pY) (coprod.inr ≫ splitStr pX) ≫ pbL₂ (splitStr pX) (splitStr pY) := by
  apply pullback.hom_ext <;> simp

lemma pieceMap_smashSec : pieceMap pX pY ≫ smashSec pX pY =
    pbR₂ (splitStr pY) (coprod.inr ≫ splitStr pX) ≫ pbL₂ (splitStr pX) (splitStr pY) := by
  apply pullback.hom_ext <;> simp [pieceMap, smashSec]

lemma smashSec_smashQ : smashSec pX pY ≫ smashQ pX pY = coprod.inr := by
  have h : smashSec pX pY = pieceMapInv pX pY ≫
      pbR₂ (splitStr pY) (coprod.inr ≫ splitStr pX) ≫ pbL₂ (splitStr pX) (splitStr pY) := by
    apply pullback.hom_ext <;> simp [smashSec, pieceMapInv]
  rw [h, Category.assoc, Category.assoc, pbL₂_smashQ, pbR₂_smashQInner, ← Category.assoc,
    pieceMapInv_pieceMap, Category.id_comp]

/-- On `X ×_B B` the quotient map is the basepoint map. -/
lemma pbR₁_smashQ : pbR₁ (splitStr pY) (splitStr pX) ≫ smashQ pX pY =
    pbR₁ (splitStr pY) (splitStr pX) ≫ prodToBase pX pY ≫ coprod.inl := by
  apply BinaryCofan.IsColimit.hom_ext (pbLIsColimit (splitStr pX) (coprod.inl ≫ splitStr pY))
  · change pbL₁ _ _ ≫ _ = pbL₁ _ _ ≫ _
    rw [← Category.assoc, comm_pbL₁_pbR₁, Category.assoc, pbL₁_smashQ, ← Category.assoc,
      ← comm_pbL₁_pbR₁, Category.assoc]
  · change pbL₂ _ _ ≫ _ = pbL₂ _ _ ≫ _
    rw [← Category.assoc, comm_pbL₂_pbR₁, Category.assoc, pbL₂_smashQ, pbR₁_smashQInner,
      ← Category.assoc (pbR₁ _ _), ← comm_pbL₂_pbR₁, Category.assoc]

/-- The universal property of the split smash: a map `h : X ×_B Y ⟶ Z` to a pointed object
factors uniquely through `q` by a pointed map iff `h` is the basepoint map on `B ×_B Y` and on
`X ×_B B`. -/
theorem smashQ_factor_iff {Z : C} (z : B ⟶ Z) (h : splitProd pX pY ⟶ Z) :
    (∃! k : splitSmash pX pY ⟶ Z, coprod.inl ≫ k = z ∧ smashQ pX pY ≫ k = h) ↔
      (pbL₁ (splitStr pX) (splitStr pY) ≫ h =
          pbL₁ (splitStr pX) (splitStr pY) ≫ prodToBase pX pY ≫ z ∧
        pbR₁ (splitStr pY) (splitStr pX) ≫ h =
          pbR₁ (splitStr pY) (splitStr pX) ≫ prodToBase pX pY ≫ z) := by
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, -⟩
    subst hk1 hk2
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc, pbL₁_smashQ, Category.assoc, Category.assoc, Category.assoc]
    · rw [← Category.assoc, pbR₁_smashQ, Category.assoc, Category.assoc, Category.assoc]
  · rintro ⟨h1, h2⟩
    refine ⟨coprod.desc z (smashSec pX pY ≫ h), ⟨coprod.inl_desc _ _, ?_⟩, ?_⟩
    · apply BinaryCofan.IsColimit.hom_ext (pbLIsColimit (splitStr pX) (splitStr pY))
      · change pbL₁ _ _ ≫ _ = pbL₁ _ _ ≫ _
        rw [← Category.assoc, pbL₁_smashQ, h1, Category.assoc, Category.assoc, Category.assoc,
          coprod.inl_desc]
        simp only [prodToBase, Category.assoc]
      · change pbL₂ _ _ ≫ _ = pbL₂ _ _ ≫ _
        rw [← Category.assoc, pbL₂_smashQ]
        apply BinaryCofan.IsColimit.hom_ext
          (pbRIsColimit (splitStr pY) (coprod.inr ≫ splitStr pX))
        · change pbR₁ _ _ ≫ _ = pbR₁ _ _ ≫ _
          rw [← Category.assoc, pbR₁_smashQInner]
          simp only [Category.assoc]
          rw [coprod.inl_desc, ← Category.assoc (pbR₁ _ _) (pbL₂ _ _) h, ← comm_pbL₂_pbR₁,
            Category.assoc, h2, ← Category.assoc (pbL₂ _ _) (pbR₁ _ _), comm_pbL₂_pbR₁]
          simp only [Category.assoc]
        · change pbR₂ _ _ ≫ _ = pbR₂ _ _ ≫ _
          rw [← Category.assoc, pbR₂_smashQInner, Category.assoc, coprod.inr_desc,
            ← Category.assoc, pieceMap_smashSec, Category.assoc]
    · rintro k ⟨hk1, hk2⟩
      apply coprod.hom_ext
      · rw [hk1, coprod.inl_desc]
      · rw [coprod.inr_desc, ← hk2, ← Category.assoc, smashSec_smashQ]

end smash

end StableAdams.AlgebraicPermutativeCategories
