module

public import StableAdams.CategoryTheory.Extensive.SplitPointed.SmashAssociator
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compatibility of the smash quotient with fiber-product associators and swaps

The represented smash quotient carries the fiber-product associator and swap to the smash
associator and braid.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]
variable {B X' Y' Z' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B) (pZ : Z' ⟶ B)

/-- The quotient of the first two factors, `(X ×_B Y) ×_B Z ⟶ (X ∧ Y) ×_B Z`. -/
noncomputable def quotL :
    pullback (prodToBase pX pY) (splitStr pZ) ⟶ splitProd (pullback.fst pX pY ≫ pX) pZ :=
  pullback.map _ _ _ _ (smashQ pX pY) (𝟙 _) (𝟙 B) (by rw [Category.comp_id, smashQ_str])
    (by rw [Category.comp_id, Category.id_comp])

/-- The quotient of the last two factors, `X ×_B (Y ×_B Z) ⟶ X ×_B (Y ∧ Z)`. -/
noncomputable def quotR :
    pullback (splitStr pX) (prodToBase pY pZ) ⟶ splitProd pX (pullback.fst pY pZ ≫ pY) :=
  pullback.map _ _ _ _ (𝟙 _) (smashQ pY pZ) (𝟙 B) (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, smashQ_str])

/-- The fiber-product associator `(X ×_B Y) ×_B Z ⟶ X ×_B (Y ×_B Z)`. -/
noncomputable def fibAssocC :
    pullback (prodToBase pX pY) (splitStr pZ) ⟶ pullback (splitStr pX) (prodToBase pY pZ) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition (f := splitStr pX) (g := splitStr pY)]
      exact pullback.condition))
    (by
      change _ = _ ≫ pullback.fst _ _ ≫ splitStr pY
      rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition,
        ← pullback.condition (f := splitStr pX) (g := splitStr pY)]
      exact pullback.condition.symm)

variable {pX pY pZ} {T : C}

omit [FinitaryExtensive C] in
lemma pt_eq_lift {P Q R : C} {f : P ⟶ R} {g : Q ⟶ R} (q : T ⟶ pullback f g) :
    q = pullback.lift (q ≫ pullback.fst _ _) (q ≫ pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, pullback.condition]) := by
  apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd]

@[reassoc] lemma quotL_fst (q : T ⟶ pullback (prodToBase pX pY) (splitStr pZ)) :
    q ≫ quotL pX pY pZ ≫ pullback.fst _ _ = q ≫ pullback.fst _ _ ≫ smashQ pX pY := by
  rw [quotL, pbMap_fst]

@[reassoc] lemma quotL_snd (q : T ⟶ pullback (prodToBase pX pY) (splitStr pZ)) :
    q ≫ quotL pX pY pZ ≫ pullback.snd _ _ = q ≫ pullback.snd _ _ := by
  rw [quotL, pbMap_snd, Category.comp_id]

@[reassoc] lemma quotR_fst (q : T ⟶ pullback (splitStr pX) (prodToBase pY pZ)) :
    q ≫ quotR pX pY pZ ≫ pullback.fst _ _ = q ≫ pullback.fst _ _ := by
  rw [quotR, pbMap_fst, Category.comp_id]

@[reassoc] lemma quotR_snd (q : T ⟶ pullback (splitStr pX) (prodToBase pY pZ)) :
    q ≫ quotR pX pY pZ ≫ pullback.snd _ _ = q ≫ pullback.snd _ _ ≫ smashQ pY pZ := by
  rw [quotR, pbMap_snd]

/-- A point of `B ⨿ X'` lying in one of the two summands. -/
def IsSplitPure {X'' : C} (c : T ⟶ B ⨿ X'') : Prop :=
  (∃ b : T ⟶ B, c = b ≫ coprod.inl) ∨ ∃ x : T ⟶ X'', c = x ≫ coprod.inr

lemma IsSplitPure.comp {T' X'' : C} {c : T ⟶ B ⨿ X''} (h : IsSplitPure c) (r : T' ⟶ T) :
    IsSplitPure (r ≫ c) := by
  rcases h with ⟨b, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inl ⟨r ≫ b, (Category.assoc _ _ _).symm⟩
  · exact Or.inr ⟨r ≫ x, (Category.assoc _ _ _).symm⟩

lemma split_ext1 {W X'' : C} (c : T ⟶ B ⨿ X'') {u w : T ⟶ W}
    (h : ∀ {P : C} (q : P ⟶ T), IsSplitPure (q ≫ c) → q ≫ u = q ≫ w) : u = w :=
  hom_ext_coprod c (fun q b hb => h q (Or.inl ⟨b, hb⟩)) (fun q x hx => h q (Or.inr ⟨x, hx⟩))

lemma split_ext2 {W X₁ X₂ : C} (c₁ : T ⟶ B ⨿ X₁) (c₂ : T ⟶ B ⨿ X₂) {u w : T ⟶ W}
    (h : ∀ {P : C} (q : P ⟶ T), IsSplitPure (q ≫ c₁) → IsSplitPure (q ≫ c₂) → q ≫ u = q ≫ w) :
    u = w :=
  split_ext1 c₁ fun q₁ h₁ => split_ext1 (q₁ ≫ c₂) fun q₂ h₂ => by
    have := h (q₂ ≫ q₁) (by simpa only [Category.assoc] using h₁.comp q₂)
      (by simpa only [Category.assoc] using h₂)
    simpa only [Category.assoc] using this

lemma split_ext3 {W X₁ X₂ X₃ : C} (c₁ : T ⟶ B ⨿ X₁) (c₂ : T ⟶ B ⨿ X₂) (c₃ : T ⟶ B ⨿ X₃)
    {u w : T ⟶ W}
    (h : ∀ {P : C} (q : P ⟶ T), IsSplitPure (q ≫ c₁) → IsSplitPure (q ≫ c₂) →
      IsSplitPure (q ≫ c₃) → q ≫ u = q ≫ w) : u = w :=
  split_ext1 c₁ fun q₁ h₁ => split_ext1 (q₁ ≫ c₂) fun q₂ h₂ => split_ext1 (q₂ ≫ q₁ ≫ c₃)
    fun q₃ h₃ => by
      have := h (q₃ ≫ q₂ ≫ q₁) (by simpa only [Category.assoc] using (h₁.comp q₂).comp q₃)
        (by simpa only [Category.assoc] using h₂.comp q₃) (by simpa only [Category.assoc] using h₃)
      simpa only [Category.assoc] using this

@[reassoc (attr := simp)] lemma fibAssocC_fst :
    fibAssocC pX pY pZ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma fibAssocC_snd_fst :
    fibAssocC pX pY pZ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ := by
  rw [fibAssocC, pullback.lift_snd_assoc, pullback.lift_fst]

@[reassoc (attr := simp)] lemma fibAssocC_snd_snd :
    fibAssocC pX pY pZ ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [fibAssocC, pullback.lift_snd_assoc, pullback.lift_snd]

section assoc

variable (q : T ⟶ pullback (prodToBase pX pY) (splitStr pZ))

lemma qc12 : (q ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ splitStr pX =
    (q ≫ pullback.fst _ _ ≫ pullback.snd _ _) ≫ splitStr pY := by
  simp only [Category.assoc, pullback.condition]

lemma qc3 : q ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ splitStr pX =
    q ≫ pullback.snd _ _ ≫ splitStr pZ := by
  have := q ≫= pullback.condition (f := prodToBase pX pY) (g := splitStr pZ)
  simpa only [Category.assoc] using this

lemma qc23 : (q ≫ pullback.fst _ _ ≫ pullback.snd _ _) ≫ splitStr pY =
    (q ≫ pullback.snd _ _) ≫ splitStr pZ := by
  rw [← qc12, Category.assoc, Category.assoc, Category.assoc, qc3]

/-- The left route on an arbitrary point. -/
@[reassoc] lemma quotL_pt : q ≫ quotL pX pY pZ ≫ smashQ (pullback.fst pX pY ≫ pX) pZ =
    pullback.lift (pullback.lift (q ≫ pullback.fst _ _ ≫ pullback.fst _ _)
        (q ≫ pullback.fst _ _ ≫ pullback.snd _ _) (qc12 q) ≫ smashQ pX pY) (q ≫ pullback.snd _ _)
      (by rw [Category.assoc, smashQ_str]; erw [pullback.lift_fst_assoc]
          simpa only [Category.assoc] using qc3 q) ≫ smashQ (pullback.fst pX pY ≫ pX) pZ := by
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, quotL_fst, pullback.lift_fst, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
  · rw [Category.assoc, quotL_snd, pullback.lift_snd]

/-- The right route on an arbitrary point. -/
lemma quotR_pt : q ≫ fibAssocC pX pY pZ ≫ quotR pX pY pZ ≫ smashQ pX (pullback.fst pY pZ ≫ pY) =
    pullback.lift (q ≫ pullback.fst _ _ ≫ pullback.fst _ _)
      (pullback.lift (q ≫ pullback.fst _ _ ≫ pullback.snd _ _) (q ≫ pullback.snd _ _) (qc23 q) ≫
        smashQ pY pZ)
      (by rw [Category.assoc (pullback.lift _ _ _), smashQ_str]; erw [pullback.lift_fst_assoc]
          simpa only [Category.assoc] using qc12 q) ≫ smashQ pX (pullback.fst pY pZ ≫ pY) := by
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, quotR_fst, pullback.lift_fst, Category.assoc, fibAssocC_fst]
  · rw [Category.assoc, quotR_snd, pullback.lift_snd, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc, fibAssocC_snd_fst]
    · rw [pullback.lift_snd, Category.assoc, Category.assoc, fibAssocC_snd_snd]

end assoc

lemma lift_assocC (x : T ⟶ X') (y : T ⟶ Y') (z : T ⟶ Z') (h₁ : x ≫ pX = y ≫ pY)
    (h₂ : pullback.lift x y h₁ ≫ pullback.fst pX pY ≫ pX = z ≫ pZ) :
    pullback.lift (pullback.lift x y h₁) z h₂ ≫ assocC pX pY pZ =
      pullback.lift x (pullback.lift y z (by rw [← h₁, ← h₂, pullback.lift_fst_assoc]))
        (by rw [pullback.lift_fst_assoc]; exact h₁) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, assocC_fst, pullback.lift_fst, pullback.lift_fst_assoc]
  · apply pullback.hom_ext
    · simp only [Category.assoc, assocC_snd_fst, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · simp only [Category.assoc, assocC_snd_snd, pullback.lift_snd, pullback.lift_snd_assoc]

variable (pX pY pZ) in
/-- The smash quotient
carries the fiber-product associator to the smash associator. -/
theorem quot_assoc :
    quotL pX pY pZ ≫ smashQ (pullback.fst pX pY ≫ pX) pZ ≫ smashAssoc pX pY pZ =
      fibAssocC pX pY pZ ≫ quotR pX pY pZ ≫ smashQ pX (pullback.fst pY pZ ≫ pY) := by
  apply split_ext3 (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.fst _ _ ≫ pullback.snd _ _)
    (pullback.snd _ _)
  intro P q h₁ h₂ h₃
  rw [quotL_pt_assoc, quotR_pt]
  rcases h₁ with ⟨b₁, h1⟩ | ⟨x, h1⟩ <;> rcases h₂ with ⟨b₂, h2⟩ | ⟨y, h2⟩ <;>
    rcases h₃ with ⟨b₃, h3⟩ | ⟨z, h3⟩
  · -- B B B
    rw [lift_smashQ_of_left_assoc _ _ _ b₁ (lift_smashQ_of_left _ _ _ b₁ h1), inl_smashAssoc,
      lift_smashQ_of_left _ _ _ b₁ h1]
  · -- B B Z
    rw [lift_smashQ_of_left_assoc _ _ _ b₁ (lift_smashQ_of_left _ _ _ b₁ h1), inl_smashAssoc,
      lift_smashQ_of_left _ _ _ b₁ h1]
  · -- B Y B
    rw [lift_smashQ_of_left_assoc _ _ _ b₁ (lift_smashQ_of_left _ _ _ b₁ h1), inl_smashAssoc,
      lift_smashQ_of_left _ _ _ b₁ h1]
  · -- B Y Z
    rw [lift_smashQ_of_left_assoc _ _ _ b₁ (lift_smashQ_of_left _ _ _ b₁ h1), inl_smashAssoc,
      lift_smashQ_of_left _ _ _ b₁ h1]
  · -- X B B
    rw [lift_smashQ_of_left_assoc _ _ _ b₂ (lift_smashQ_of_right _ _ _ b₂ h2), inl_smashAssoc,
      lift_smashQ_of_right _ _ _ b₂ (lift_smashQ_of_left _ _ _ b₂ h2)]
  · -- X B Z
    rw [lift_smashQ_of_left_assoc _ _ _ b₂ (lift_smashQ_of_right _ _ _ b₂ h2), inl_smashAssoc,
      lift_smashQ_of_right _ _ _ b₂ (lift_smashQ_of_left _ _ _ b₂ h2)]
  · -- X Y B
    rw [lift_smashQ_of_right_assoc _ _ _ b₃ h3, inl_smashAssoc,
      lift_smashQ_of_right _ _ _ b₃ (lift_smashQ_of_right _ _ _ b₃ h3)]
  · -- X Y Z
    rw [lift_smashQ_of_inr_assoc _ _ _ _ _ (lift_smashQ_of_inr _ _ _ x y h1 h2) h3, inr_smashAssoc,
      lift_smashQ_of_inr _ _ _ _ _ h1 (lift_smashQ_of_inr _ _ _ y z h2 h3), ← Category.assoc,
      lift_assocC]


omit [FinitaryExtensive C] in
@[reassoc] lemma lift_braidC_gen {X'' Y'' : C} {f : X'' ⟶ B} {g : Y'' ⟶ B} (u : T ⟶ X'')
    (v : T ⟶ Y'') (h : u ≫ f = v ≫ g) :
    pullback.lift u v h ≫ braidC f g = pullback.lift v u h.symm := by
  apply pullback.hom_ext <;> simp only [Category.assoc, braidC_fst, braidC_snd,
    pullback.lift_fst, pullback.lift_snd]

variable (pX pY) in
/-- The smash quotient
carries the fiber-product swap to the smash braid. -/
theorem quot_braid :
    smashQ pX pY ≫ smashBraid pX pY = braidC (splitStr pX) (splitStr pY) ≫ smashQ pY pX := by
  apply split_ext2 (pullback.fst (splitStr pX) (splitStr pY)) (pullback.snd _ _)
  intro P q h₁ h₂
  rw [pt_eq_lift q]
  rcases h₁ with ⟨b, h1⟩ | ⟨x, h1⟩
  · rw [lift_smashQ_of_left_assoc _ _ _ _ h1, smashBraid, coprod.inl_map, Category.id_comp,
      lift_braidC_gen_assoc, lift_smashQ_of_right _ _ _ _ h1]
  rcases h₂ with ⟨b, h2⟩ | ⟨y, h2⟩
  · rw [lift_smashQ_of_right_assoc _ _ _ _ h2, smashBraid, coprod.inl_map, Category.id_comp,
      lift_braidC_gen_assoc, lift_smashQ_of_left _ _ _ _ h2]
  · rw [lift_smashQ_of_inr_assoc _ _ _ _ _ h1 h2, smashBraid, coprod.inr_map, lift_braidC_gen_assoc,
      lift_braidC_gen_assoc, lift_smashQ_of_inr _ _ _ _ _ h2 h1]

end StableAdams.AlgebraicPermutativeCategories
