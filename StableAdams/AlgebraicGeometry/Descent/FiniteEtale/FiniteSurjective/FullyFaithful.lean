module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.MapDescent

@[expose] public section

/-!
# Fullness of the comparison functor along a finite surjective morphism

Stacks 41.20.3(1) in the finite étale setting.

* `kernel_eq`: a morphism of canonical descent data `g : (p^*U₁, can) ⟶ (p^*U₂, can)` gives `h = g ≫ pr : p^*U₁ ⟶ U₂`
  over `Z`, equalized by the kernel pair of `p^*U₁ ⟶ U₁` (the compatibility with `can`, pulled back along the
  canonical map from the kernel pair to `p₁^* p^* U₁`);
* **`finiteEtaleToDescent_full`**: for `p` finite and surjective the comparison functor is full
  (`descend_map`).
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

variable {X Z : Scheme.{u}} (p : X ⟶ Z)

section kernel

variable {U₁ U₂ : FiniteEtaleOver Z} (g : (finiteEtaleToDescent p).obj U₁ ⟶ (finiteEtaleToDescent p).obj U₂)

/-- The kernel pair of `p^*U₁ ⟶ U₁` maps to `p₁^* p^* U₁`. -/
noncomputable def kerToR :
    pullback (pullback.fst U₁.obj.hom p) (pullback.fst U₁.obj.hom p) ⟶
      ((pb (p₁ p)).obj ((pb p).obj U₁.obj)).left :=
  pullback.lift (pullback.fst _ _)
    (pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
      simp only [Category.assoc, ← pullback.condition (f := U₁.obj.hom) (g := p)]
      rw [← Category.assoc, pullback.condition (f := pullback.fst U₁.obj.hom p) (g := pullback.fst U₁.obj.hom p),
        Category.assoc]))
    (by simp)

/-- The descent-compatibility of `g`, pulled back to the kernel pair. -/
theorem kernel_eq :
    pullback.fst (pullback.fst U₁.obj.hom p) (pullback.fst U₁.obj.hom p) ≫ (g : Datum.Hom _ _).f.hom.left ≫
        pullback.fst U₂.obj.hom p =
      pullback.snd (pullback.fst U₁.obj.hom p) (pullback.fst U₁.obj.hom p) ≫ (g : Datum.Hom _ _).f.hom.left ≫
        pullback.fst U₂.obj.hom p := by
  have hc : (pb (p₁ p)).map (g : Datum.Hom _ _).f.hom ≫ (canIso p U₂.obj).hom =
      (canIso p U₁.obj).hom ≫ (pb (p₂ p)).map (g : Datum.Hom _ _).f.hom := (g : Datum.Hom _ _).comm
  have hc' := congrArg (fun φ => kerToR p ≫ φ.left ≫ pullback.fst _ _ ≫ pullback.fst U₂.obj.hom p) hc
  simp only [Over.comp_left, Category.assoc] at hc'
  have hL : kerToR p ≫ ((pb (p₁ p)).map (g : Datum.Hom _ _).f.hom).left ≫ (canIso p U₂.obj).hom.left ≫
      pullback.fst _ _ ≫ pullback.fst U₂.obj.hom p =
      pullback.fst (pullback.fst U₁.obj.hom p) (pullback.fst U₁.obj.hom p) ≫ (g : Datum.Hom _ _).f.hom.left ≫
        pullback.fst U₂.obj.hom p := by
    show kerToR p ≫ pullback.lift (pullback.fst ((pb p).obj U₁.obj).hom (p₁ p) ≫ (g : Datum.Hom _ _).f.hom.left)
      (pullback.snd _ _) _ ≫ (canIso p U₂.obj).hom.left ≫ pullback.fst _ _ ≫ pullback.fst U₂.obj.hom p = _
    simp [kerToR, canIso, cmp]
  have hR : kerToR p ≫ (canIso p U₁.obj).hom.left ≫ ((pb (p₂ p)).map (g : Datum.Hom _ _).f.hom).left ≫
      pullback.fst _ _ ≫ pullback.fst U₂.obj.hom p =
      pullback.snd (pullback.fst U₁.obj.hom p) (pullback.fst U₁.obj.hom p) ≫ (g : Datum.Hom _ _).f.hom.left ≫
        pullback.fst U₂.obj.hom p := by
    have hs : kerToR p ≫ (canIso p U₁.obj).hom.left ≫ pullback.fst _ _ =
        pullback.snd (pullback.fst U₁.obj.hom p) (pullback.fst U₁.obj.hom p) := by
      apply pullback.hom_ext
      · simp [kerToR, canIso, cmp, pullback.condition]
      · simp [kerToR, canIso, cmp]
    show kerToR p ≫ (canIso p U₁.obj).hom.left ≫ pullback.lift (pullback.fst ((pb p).obj U₁.obj).hom (p₂ p) ≫
      (g : Datum.Hom _ _).f.hom.left) (pullback.snd _ _) _ ≫ pullback.fst _ _ ≫ pullback.fst U₂.obj.hom p = _
    rw [pullback.lift_fst_assoc]
    simp only [← Category.assoc] at hs ⊢
    rw [hs]
  rw [← hL, ← hR]
  exact hc'

end kernel

variable [IsFinite p] [Surjective p]

/-- **Every morphism of canonical descent data descends.** -/
theorem exists_descend {U₁ U₂ : FiniteEtaleOver Z}
    (g : (finiteEtaleToDescent p).obj U₁ ⟶ (finiteEtaleToDescent p).obj U₂) :
    ∃ φ : U₁ ⟶ U₂, (finiteEtaleToDescent p).map φ = g := by
  have hh : pullback.fst U₁.obj.hom p ≫ U₁.obj.hom =
      ((g : Datum.Hom _ _).f.hom.left ≫ pullback.fst U₂.obj.hom p) ≫ U₂.obj.hom := by
    have hw : (g : Datum.Hom _ _).f.hom.left ≫ pullback.snd U₂.obj.hom p = pullback.snd U₁.obj.hom p :=
      Over.w (g : Datum.Hom _ _).f.hom
    rw [pullback.condition, Category.assoc, pullback.condition, ← Category.assoc]
    erw [hw]
  obtain ⟨φ, hφb, hφq⟩ := descend_map (pullback.fst U₁.obj.hom p) U₂.obj.hom U₁.obj.hom
    ((g : Datum.Hom _ _).f.hom.left ≫ pullback.fst U₂.obj.hom p) hh
    (by simpa only [Category.assoc] using kernel_eq p g)
  refine ⟨ObjectProperty.homMk (Over.homMk φ hφb), ?_⟩
  ext : 1
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  show pullback.lift (pullback.fst U₁.obj.hom p ≫ φ) (pullback.snd _ _) _ = (g : Datum.Hom _ _).f.hom.left
  apply pullback.hom_ext
  · rw [pullback.lift_fst, hφq]; rfl
  · rw [pullback.lift_snd]; exact (Over.w (g : Datum.Hom _ _).f.hom).symm

instance finiteEtaleToDescent_full : (finiteEtaleToDescent p).Full where
  map_surjective g := exists_descend p g

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
