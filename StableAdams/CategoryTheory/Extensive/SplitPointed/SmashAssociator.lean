module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Associativity of the split pointed smash
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

/-- Pulling the coproduct `X₁ ⨿ X₂` back along `a : T ⟶ X₁ ⨿ X₂` decomposes `T`. -/
noncomputable def coprodPullbackIsColimit {T X₁ X₂ : C} (a : T ⟶ X₁ ⨿ X₂) :
    IsColimit (BinaryCofan.mk (pullback.fst a coprod.inl) (pullback.fst a coprod.inr)) :=
  (((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ (coprodIsCoprod X₁ X₂)))
    (BinaryCofan.mk (pullback.fst a coprod.inl) (pullback.fst a coprod.inr))
    (pullback.snd _ _) (pullback.snd _ _) a pullback.condition.symm pullback.condition.symm
    |>.mpr ⟨IsPullback.of_hasPullback _ _, IsPullback.of_hasPullback _ _⟩).some

omit [HasPullbacks C] in
/-- Maps out of `T` agree if they agree on both pieces of a map `T ⟶ X₁ ⨿ X₂`. -/
lemma hom_ext_coprod {T X₁ X₂ W : C} (a : T ⟶ X₁ ⨿ X₂) {u w : T ⟶ W}
    (h₁ : ∀ {P : C} (p : P ⟶ T) (x : P ⟶ X₁), p ≫ a = x ≫ coprod.inl → p ≫ u = p ≫ w)
    (h₂ : ∀ {P : C} (p : P ⟶ T) (x : P ⟶ X₂), p ≫ a = x ≫ coprod.inr → p ≫ u = p ≫ w) :
    u = w :=
  BinaryCofan.IsColimit.hom_ext (coprodPullbackIsColimit a)
    (h₁ _ (pullback.snd _ _) pullback.condition) (h₂ _ (pullback.snd _ _) pullback.condition)

section pure

variable {B X' Y' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B)

/-- A point with first coordinate at the basepoint maps to the basepoint. -/
lemma lift_inl_smashQ {T : C} (x₀ : T ⟶ B) (y : T ⟶ B ⨿ Y')
    (h : (x₀ ≫ coprod.inl) ≫ splitStr pX = y ≫ splitStr pY) :
    pullback.lift (x₀ ≫ coprod.inl) y h ≫ smashQ pX pY = x₀ ≫ coprod.inl := by
  have e : pullback.lift (x₀ ≫ coprod.inl) y h = pullback.lift x₀ y (by
      rw [inl_splitStr]; simpa using h) ≫ pbL₁ (splitStr pX) (splitStr pY) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pbL₁_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, pbL₁_snd, pullback.lift_snd]
  rw [e, Category.assoc, pbL₁_smashQ, ← Category.assoc, ← Category.assoc]
  congr 1
  simp only [prodToBase, Category.assoc]
  rw [pbL₁_fst_assoc, pullback.lift_fst_assoc, inl_splitStr, Category.comp_id]

/-- A point with second coordinate at the basepoint maps to the basepoint. -/
lemma lift_inl_smashQ' {T : C} (x : T ⟶ B ⨿ X') (y₀ : T ⟶ B)
    (h : x ≫ splitStr pX = (y₀ ≫ coprod.inl) ≫ splitStr pY) :
    pullback.lift x (y₀ ≫ coprod.inl) h ≫ smashQ pX pY = y₀ ≫ coprod.inl := by
  have e : pullback.lift x (y₀ ≫ coprod.inl) h = pullback.lift x y₀ (by
      rw [inl_splitStr] at *; simpa using h) ≫ pbR₁ (splitStr pY) (splitStr pX) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pbR₁_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, pbR₁_snd, pullback.lift_snd_assoc]
  rw [e, Category.assoc, pbR₁_smashQ, ← Category.assoc, ← Category.assoc]
  congr 1
  simp only [prodToBase, Category.assoc]
  rw [pbR₁_fst_assoc, pullback.lift_fst_assoc, h, Category.assoc, inl_splitStr, Category.comp_id]

/-- A point in the complements maps to the non-basepoint summand. -/
lemma lift_inr_smashQ {T : C} (x : T ⟶ X') (y : T ⟶ Y')
    (h : (x ≫ coprod.inr) ≫ splitStr pX = (y ≫ coprod.inr) ≫ splitStr pY) :
    pullback.lift (x ≫ coprod.inr) (y ≫ coprod.inr) h ≫ smashQ pX pY =
      pullback.lift x y (by simpa using h) ≫ coprod.inr := by
  have e : pullback.lift (x ≫ coprod.inr) (y ≫ coprod.inr) h =
      pullback.lift x y (by simpa using h) ≫ smashSec pX pY := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, smashSec, pbMap_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, smashSec, pbMap_snd, pullback.lift_snd_assoc]
  rw [e, Category.assoc, smashSec_smashQ]

end pure

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

omit [FinitaryExtensive C] in
lemma comp_pullbackLift {T T' X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (k : T' ⟶ T) (a : T ⟶ X)
    (b : T ⟶ Y) (h : a ≫ f = b ≫ g) :
    k ≫ pullback.lift a b h = pullback.lift (k ≫ a) (k ≫ b) (by rw [Category.assoc, h,
      Category.assoc]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

variable {B X' Y' : C} {pX : X' ⟶ B} {pY : Y' ⟶ B}

@[reassoc]
lemma lift_smashQ_of_left {T : C} (a : T ⟶ B ⨿ X') (y : T ⟶ B ⨿ Y')
    (h : a ≫ splitStr pX = y ≫ splitStr pY) (x₀ : T ⟶ B) (ha : a = x₀ ≫ coprod.inl) :
    pullback.lift a y h ≫ smashQ pX pY = x₀ ≫ coprod.inl := by
  subst ha; exact lift_inl_smashQ pX pY x₀ y h

@[reassoc]
lemma lift_smashQ_of_right {T : C} (x : T ⟶ B ⨿ X') (b : T ⟶ B ⨿ Y')
    (h : x ≫ splitStr pX = b ≫ splitStr pY) (y₀ : T ⟶ B) (hb : b = y₀ ≫ coprod.inl) :
    pullback.lift x b h ≫ smashQ pX pY = y₀ ≫ coprod.inl := by
  subst hb; exact lift_inl_smashQ' pX pY x y₀ h

@[reassoc]
lemma lift_smashQ_of_inr {T : C} (a : T ⟶ B ⨿ X') (b : T ⟶ B ⨿ Y')
    (h : a ≫ splitStr pX = b ≫ splitStr pY) (x : T ⟶ X') (y : T ⟶ Y')
    (ha : a = x ≫ coprod.inr) (hb : b = y ≫ coprod.inr) :
    pullback.lift a b h ≫ smashQ pX pY = pullback.lift x y (by
      have := h; rw [ha, hb, Category.assoc, Category.assoc, inr_splitStr, inr_splitStr] at this
      exact this) ≫ coprod.inr := by
  subst ha hb; exact lift_inr_smashQ pX pY x y h

variable {X₂ Y₂ : C} {pX₂ : X₂ ⟶ B} {pY₂ : Y₂ ⟶ B}

/-- The smash map on complement points: `z ↦ q(f z₁, g z₂)`. -/
@[reassoc]
lemma inr_smashMap_pt {T : C} (f : SplitHom pX pX₂) (g : SplitHom pY pY₂)
    (z : T ⟶ pullback pX pY) :
    z ≫ coprod.inr ≫ smashMap f g =
      pullback.lift (z ≫ pullback.fst _ _ ≫ coprod.inr ≫ f.hom)
        (z ≫ pullback.snd _ _ ≫ coprod.inr ≫ g.hom) (by
          simp only [Category.assoc, SplitHom.comm, inr_splitStr]
          rw [pullback.condition]) ≫ smashQ pX₂ pY₂ := by
  rw [smashMap, coprod.inr_desc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, splitProdMap_fst, ← Category.assoc, Category.assoc z, smashSec, pbMap_fst,
      pullback.lift_fst]
    simp only [Category.assoc]
  · rw [Category.assoc, splitProdMap_snd, ← Category.assoc, Category.assoc z, smashSec, pbMap_snd,
      pullback.lift_snd]
    simp only [Category.assoc]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

section assoc

variable {B X' Y' Z' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B) (pZ : Z' ⟶ B)

/-- Reassociation of complements `(X' ×_B Y') ×_B Z' ⟶ X' ×_B (Y' ×_B Z')`. -/
noncomputable def assocC :
    pullback (pullback.fst pX pY ≫ pX) pZ ⟶ pullback pX (pullback.fst pY pZ ≫ pY) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition]; exact pullback.condition))
    (by
      rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.assoc,
        Category.assoc]
      exact congrArg (fun k => pullback.fst (pullback.fst pX pY ≫ pX) pZ ≫ k)
        (pullback.condition (f := pX) (g := pY)))

@[reassoc (attr := simp)] lemma assocC_fst :
    assocC pX pY pZ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma assocC_snd_fst :
    assocC pX pY pZ ≫ pullback.snd _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd _ _ := by
  rw [assocC, pullback.lift_snd_assoc, pullback.lift_fst]

@[reassoc (attr := simp)] lemma assocC_snd_snd :
    assocC pX pY pZ ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [assocC, pullback.lift_snd_assoc, pullback.lift_snd]

/-- The associator `(X ∧ Y) ∧ Z ⟶ X ∧ (Y ∧ Z)` of split smashes. -/
noncomputable def smashAssoc :
    splitSmash (pullback.fst pX pY ≫ pX) pZ ⟶ splitSmash pX (pullback.fst pY pZ ≫ pY) :=
  coprod.desc coprod.inl (assocC pX pY pZ ≫ coprod.inr)

lemma inl_smashAssoc : coprod.inl ≫ smashAssoc pX pY pZ = coprod.inl := coprod.inl_desc _ _

lemma inr_smashAssoc : coprod.inr ≫ smashAssoc pX pY pZ = assocC pX pY pZ ≫ coprod.inr :=
  coprod.inr_desc _ _

end assoc

/-- The smash of two pointed maps, as a pointed map. -/
noncomputable def smashSplitHom {B X₁ Y₁ X₂ Y₂ : C} {p₁ : X₁ ⟶ B} {q₁ : Y₁ ⟶ B} {p₂ : X₂ ⟶ B}
    {q₂ : Y₂ ⟶ B} (f : SplitHom p₁ p₂) (g : SplitHom q₁ q₂) :
    SplitHom (pullback.fst p₁ q₁ ≫ p₁) (pullback.fst p₂ q₂ ≫ p₂) where
  hom := smashMap f g
  base := smashMap_inl f g
  comm := smashMap_str f g

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

variable {B X' Y' Z' X₂ Y₂ Z₂ : C} {pX : X' ⟶ B} {pY : Y' ⟶ B} {pZ : Z' ⟶ B}
  {pX₂ : X₂ ⟶ B} {pY₂ : Y₂ ⟶ B} {pZ₂ : Z₂ ⟶ B}
  (f : SplitHom pX pX₂) (g : SplitHom pY pY₂) (h : SplitHom pZ pZ₂)

lemma smashSplitHom_inr_pt {T : C} (z : T ⟶ pullback pX pY) :
    z ≫ coprod.inr ≫ (smashSplitHom f g).hom =
      pullback.lift (z ≫ pullback.fst _ _ ≫ coprod.inr ≫ f.hom)
        (z ≫ pullback.snd _ _ ≫ coprod.inr ≫ g.hom) (by
          simp only [Category.assoc, SplitHom.comm, inr_splitStr]
          rw [pullback.condition]) ≫ smashQ pX₂ pY₂ :=
  inr_smashMap_pt f g z

lemma assoc_case_x {T : C} (z : T ⟶ pullback (pullback.fst pX pY ≫ pX) pZ) (x : T ⟶ B)
    (hx : z ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr ≫ f.hom = x ≫ coprod.inl) :
    z ≫ coprod.inr ≫ smashMap (smashSplitHom f g) h ≫ smashAssoc pX₂ pY₂ pZ₂ = x ≫ coprod.inl ∧
      z ≫ assocC pX pY pZ ≫ coprod.inr ≫ smashMap f (smashSplitHom g h) = x ≫ coprod.inl := by
  constructor
  · rw [inr_smashMap_pt_assoc, lift_smashQ_of_left_assoc _ _ _ x, inl_smashAssoc]
    rw [← Category.assoc z (pullback.fst _ _), smashSplitHom_inr_pt,
      lift_smashQ_of_left _ _ _ x]
    simpa only [Category.assoc] using hx
  · rw [← Category.assoc z (assocC pX pY pZ), inr_smashMap_pt, lift_smashQ_of_left _ _ _ x]
    simpa only [Category.assoc, assocC_fst_assoc] using hx

lemma assoc_case_y {T : C} (z : T ⟶ pullback (pullback.fst pX pY ≫ pX) pZ) (y : T ⟶ B)
    (hy : z ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ coprod.inr ≫ g.hom = y ≫ coprod.inl) :
    z ≫ coprod.inr ≫ smashMap (smashSplitHom f g) h ≫ smashAssoc pX₂ pY₂ pZ₂ = y ≫ coprod.inl ∧
      z ≫ assocC pX pY pZ ≫ coprod.inr ≫ smashMap f (smashSplitHom g h) = y ≫ coprod.inl := by
  constructor
  · rw [inr_smashMap_pt_assoc, lift_smashQ_of_left_assoc _ _ _ y, inl_smashAssoc]
    rw [← Category.assoc z (pullback.fst _ _), smashSplitHom_inr_pt,
      lift_smashQ_of_right _ _ _ y]
    simpa only [Category.assoc] using hy
  · rw [← Category.assoc z (assocC pX pY pZ), inr_smashMap_pt, lift_smashQ_of_right _ _ _ y]
    rw [← Category.assoc (z ≫ assocC pX pY pZ) (pullback.snd _ _), smashSplitHom_inr_pt,
      lift_smashQ_of_left _ _ _ y]
    simpa only [Category.assoc, assocC_snd_fst_assoc] using hy

lemma assoc_case_w {T : C} (z : T ⟶ pullback (pullback.fst pX pY ≫ pX) pZ) (w : T ⟶ B)
    (hw : z ≫ pullback.snd _ _ ≫ coprod.inr ≫ h.hom = w ≫ coprod.inl) :
    z ≫ coprod.inr ≫ smashMap (smashSplitHom f g) h ≫ smashAssoc pX₂ pY₂ pZ₂ = w ≫ coprod.inl ∧
      z ≫ assocC pX pY pZ ≫ coprod.inr ≫ smashMap f (smashSplitHom g h) = w ≫ coprod.inl := by
  constructor
  · rw [inr_smashMap_pt_assoc, lift_smashQ_of_right_assoc _ _ _ w, inl_smashAssoc]
    simpa only [Category.assoc] using hw
  · rw [← Category.assoc z (assocC pX pY pZ), inr_smashMap_pt, lift_smashQ_of_right _ _ _ w]
    rw [← Category.assoc (z ≫ assocC pX pY pZ) (pullback.snd _ _), smashSplitHom_inr_pt,
      lift_smashQ_of_right _ _ _ w]
    simpa only [Category.assoc, assocC_snd_snd_assoc] using hw

lemma assoc_case_all {T : C} (z : T ⟶ pullback (pullback.fst pX pY ≫ pX) pZ) (x : T ⟶ X₂)
    (y : T ⟶ Y₂) (w : T ⟶ Z₂)
    (hx : z ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr ≫ f.hom = x ≫ coprod.inr)
    (hy : z ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ coprod.inr ≫ g.hom = y ≫ coprod.inr)
    (hw : z ≫ pullback.snd _ _ ≫ coprod.inr ≫ h.hom = w ≫ coprod.inr) :
    z ≫ coprod.inr ≫ smashMap (smashSplitHom f g) h ≫ smashAssoc pX₂ pY₂ pZ₂ =
      z ≫ assocC pX pY pZ ≫ coprod.inr ≫ smashMap f (smashSplitHom g h) := by
  have hxy : x ≫ pX₂ = y ≫ pY₂ := by
    have e1 := congrArg (· ≫ splitStr pX₂) hx
    have e2 := congrArg (· ≫ splitStr pY₂) hy
    simp only [Category.assoc, SplitHom.comm, inr_splitStr] at e1 e2
    rw [← e1, ← e2]
    exact congrArg (fun k => z ≫ pullback.fst (pullback.fst pX pY ≫ pX) pZ ≫ k)
      (pullback.condition (f := pX) (g := pY))
  have hyw : y ≫ pY₂ = w ≫ pZ₂ := by
    have e2 := congrArg (· ≫ splitStr pY₂) hy
    have e3 := congrArg (· ≫ splitStr pZ₂) hw
    simp only [Category.assoc, SplitHom.comm, inr_splitStr] at e2 e3
    rw [← e2, ← e3]
    exact (congrArg (fun k => z ≫ pullback.fst (pullback.fst pX pY ≫ pX) pZ ≫ k)
      (pullback.condition (f := pX) (g := pY))).symm.trans
      (congrArg (z ≫ ·) (pullback.condition (f := pullback.fst pX pY ≫ pX) (g := pZ)))
  have H1 : z ≫ pullback.fst _ _ ≫ coprod.inr ≫ (smashSplitHom f g).hom =
      pullback.lift x y hxy ≫ coprod.inr := by
    rw [← Category.assoc z (pullback.fst _ _), smashSplitHom_inr_pt,
      lift_smashQ_of_inr _ _ _ x y (by simpa only [Category.assoc] using hx)
        (by simpa only [Category.assoc] using hy)]
  have H2 : (z ≫ assocC pX pY pZ) ≫ pullback.snd _ _ ≫ coprod.inr ≫ (smashSplitHom g h).hom =
      pullback.lift y w hyw ≫ coprod.inr := by
    rw [← Category.assoc (z ≫ assocC pX pY pZ) (pullback.snd _ _), smashSplitHom_inr_pt,
      lift_smashQ_of_inr _ _ _ y w (by simpa only [Category.assoc, assocC_snd_fst_assoc] using hy)
        (by simpa only [Category.assoc, assocC_snd_snd_assoc] using hw)]
  rw [inr_smashMap_pt_assoc, lift_smashQ_of_inr_assoc _ _ _ (pullback.lift x y hxy) w H1 hw,
    inr_smashAssoc, ← Category.assoc z (assocC pX pY pZ), inr_smashMap_pt,
    lift_smashQ_of_inr _ _ _ x (pullback.lift y w hyw)
      (by simpa only [Category.assoc, assocC_fst_assoc] using hx) H2, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, assocC_fst, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, assocC_snd_fst, pullback.lift_fst_assoc,
        pullback.lift_snd, pullback.lift_snd, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, assocC_snd_snd, pullback.lift_snd,
        pullback.lift_snd, pullback.lift_snd]

/-- Pointwise naturality of the associator. -/
lemma smashAssoc_natural_pt {T : C} (z : T ⟶ pullback (pullback.fst pX pY ≫ pX) pZ) :
    z ≫ coprod.inr ≫ smashMap (smashSplitHom f g) h ≫ smashAssoc pX₂ pY₂ pZ₂ =
      z ≫ assocC pX pY pZ ≫ coprod.inr ≫ smashMap f (smashSplitHom g h) := by
  apply hom_ext_coprod (z ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ coprod.inr ≫ f.hom)
  · intro P p x hp
    have hc := assoc_case_x f g h (p ≫ z) x (by simpa only [Category.assoc] using hp)
    simpa only [Category.assoc] using hc.1.trans hc.2.symm
  · intro P p x hp
    apply hom_ext_coprod (p ≫ z ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ coprod.inr ≫ g.hom)
    · intro P' q y hq
      have hc := assoc_case_y f g h (q ≫ p ≫ z) y (by simpa only [Category.assoc] using hq)
      simpa only [Category.assoc] using hc.1.trans hc.2.symm
    · intro P' q y hq
      apply hom_ext_coprod (q ≫ p ≫ z ≫ pullback.snd _ _ ≫ coprod.inr ≫ h.hom)
      · intro P'' r w hr
        have hc := assoc_case_w f g h (r ≫ q ≫ p ≫ z) w (by simpa only [Category.assoc] using hr)
        simpa only [Category.assoc] using hc.1.trans hc.2.symm
      · intro P'' r w hr
        have hc := assoc_case_all f g h (r ≫ q ≫ p ≫ z) (r ≫ q ≫ x) (r ≫ y) w
          (by
            have := congrArg (fun k => r ≫ q ≫ k) hp
            simpa only [Category.assoc] using this)
          (by
            have := congrArg (fun k => r ≫ k) hq
            simpa only [Category.assoc] using this)
          (by simpa only [Category.assoc] using hr)
        simpa only [Category.assoc] using hc

/-- The associator
`(X ∧ Y) ∧ Z ⟶ X ∧ (Y ∧ Z)` is natural in arbitrary pointed maps of split objects. -/
theorem smashAssoc_natural :
    smashMap (smashSplitHom f g) h ≫ smashAssoc pX₂ pY₂ pZ₂ =
      smashAssoc pX pY pZ ≫ smashMap f (smashSplitHom g h) := by
  apply coprod.hom_ext
  · rw [← Category.assoc, smashMap_inl, inl_smashAssoc, ← Category.assoc, inl_smashAssoc,
      smashMap_inl]
  · rw [← Category.assoc coprod.inr (smashAssoc pX pY pZ), inr_smashAssoc, Category.assoc]
    have := smashAssoc_natural_pt f g h (𝟙 _)
    simpa only [Category.id_comp] using this

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

section inverse

variable {B X' Y' Z' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B) (pZ : Z' ⟶ B)

/-- The inverse reassociation `X' ×_B (Y' ×_B Z') ⟶ (X' ×_B Y') ×_B Z'`. -/
noncomputable def assocCInv :
    pullback pX (pullback.fst pY pZ ≫ pY) ⟶ pullback (pullback.fst pX pY ≫ pX) pZ :=
  pullback.lift (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _) (by
      rw [Category.assoc]; exact pullback.condition))
    (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.assoc]
      exact pullback.condition.trans
        (congrArg (fun k => pullback.snd pX (pullback.fst pY pZ ≫ pY) ≫ k)
          (pullback.condition (f := pY) (g := pZ))))

lemma assocC_assocCInv : assocC pX pY pZ ≫ assocCInv pX pY pZ = 𝟙 _ := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, assocCInv, pullback.lift_fst_assoc, pullback.lift_fst,
        assocC_fst, Category.id_comp]
    · rw [Category.assoc, Category.assoc, assocCInv, pullback.lift_fst_assoc, pullback.lift_snd,
        assocC_snd_fst, Category.id_comp]
  · rw [Category.assoc, assocCInv, pullback.lift_snd, assocC_snd_snd, Category.id_comp]

lemma assocCInv_assocC : assocCInv pX pY pZ ≫ assocC pX pY pZ = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, assocC_fst, assocCInv, pullback.lift_fst_assoc, pullback.lift_fst,
      Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, assocC_snd_fst, assocCInv, pullback.lift_fst_assoc,
        pullback.lift_snd, Category.id_comp]
    · rw [Category.assoc, Category.assoc, assocC_snd_snd, assocCInv, pullback.lift_snd,
        Category.id_comp]

/-- The associator of split smashes is an isomorphism. -/
noncomputable def smashAssocIso :
    splitSmash (pullback.fst pX pY ≫ pX) pZ ≅ splitSmash pX (pullback.fst pY pZ ≫ pY) where
  hom := smashAssoc pX pY pZ
  inv := coprod.desc coprod.inl (assocCInv pX pY pZ ≫ coprod.inr)
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, inl_smashAssoc, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, inr_smashAssoc, Category.assoc, coprod.inr_desc, ← Category.assoc,
        assocC_assocCInv, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, inl_smashAssoc, Category.comp_id]
    · rw [← Category.assoc, coprod.inr_desc, Category.assoc, inr_smashAssoc, ← Category.assoc,
        assocCInv_assocC, Category.id_comp, Category.comp_id]

end inverse

section compl

variable {B X₁ Y₁ X₂ Y₂ : C} {p₁ : X₁ ⟶ B} {q₁ : Y₁ ⟶ B} {p₂ : X₂ ⟶ B} {q₂ : Y₂ ⟶ B}

/-- A pointed map preserving complements: `id_B ⨿ c`. -/
noncomputable def complHom (c : X₁ ⟶ X₂) (hc : c ≫ p₂ = p₁) : SplitHom p₁ p₂ where
  hom := coprod.map (𝟙 B) c
  base := by rw [coprod.inl_map, Category.id_comp]
  comm := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_map, Category.id_comp, inl_splitStr, inl_splitStr]
    · rw [← Category.assoc, coprod.inr_map, Category.assoc, inr_splitStr, inr_splitStr, hc]

end compl

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

section braid

variable {B X' Y' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B)

/-- The swap of complements `X' ×_B Y' ⟶ Y' ×_B X'`. -/
noncomputable def braidC : pullback pX pY ⟶ pullback pY pX :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm

omit [FinitaryExtensive C] in
@[reassoc (attr := simp)] lemma braidC_fst : braidC pX pY ≫ pullback.fst _ _ = pullback.snd _ _ :=
  pullback.lift_fst _ _ _

omit [FinitaryExtensive C] in
@[reassoc (attr := simp)] lemma braidC_snd : braidC pX pY ≫ pullback.snd _ _ = pullback.fst _ _ :=
  pullback.lift_snd _ _ _

/-- The symmetry `X ∧ Y ⟶ Y ∧ X` of split smashes. -/
noncomputable def smashBraid : splitSmash pX pY ⟶ splitSmash pY pX :=
  coprod.map (𝟙 B) (braidC pX pY)

end braid

variable {B X' Y' X₂ Y₂ : C} {pX : X' ⟶ B} {pY : Y' ⟶ B} {pX₂ : X₂ ⟶ B} {pY₂ : Y₂ ⟶ B}
  (f : SplitHom pX pX₂) (g : SplitHom pY pY₂)

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

lemma smashAssoc_eq_map {B X' Y' Z' : C} (pX : X' ⟶ B) (pY : Y' ⟶ B) (pZ : Z' ⟶ B) :
    smashAssoc pX pY pZ = coprod.map (𝟙 B) (assocC pX pY pZ) := by
  apply coprod.hom_ext
  · rw [inl_smashAssoc, coprod.inl_map, Category.id_comp]
  · rw [inr_smashAssoc, coprod.inr_map]

variable {B W' X' Y' Z' : C} (pW : W' ⟶ B) (pX : X' ⟶ B) (pY : Y' ⟶ B) (pZ : Z' ⟶ B)

end StableAdams.AlgebraicPermutativeCategories
