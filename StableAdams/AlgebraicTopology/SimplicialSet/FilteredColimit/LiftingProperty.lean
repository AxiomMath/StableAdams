module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.FilteredColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits preserve lifting against maps of finite simplicial sets

For a small filtered `J` and `p : A ⟶ B` in `J ⥤ SSet`, if every component `p_j` has the right
lifting property against a map `i : X ⟶ Y` of finite simplicial sets, so does `colimMap p`
(the argument of `StableAdams.GammaSpaceHomotopyTheory.rlp_colimMap`, for an arbitrary finite generator).

* `hasLiftingProperty_colimMap`;
* `rlp_I_colimMap`: filtered colimits of trivial Kan fibrations are trivial Kan fibrations.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory.KQFiltered

variable {J : Type} [SmallCategory J] [IsFiltered J]

/-- **Lifting against a map of finite simplicial sets passes to filtered colimits.** -/
theorem hasLiftingProperty_colimMap {X Y : SSet.{u}} [X.Finite] [Y.Finite] (i : X ⟶ Y)
    {A B : J ⥤ SSet.{u}} (p : A ⟶ B) (hp : ∀ j, HasLiftingProperty i (p.app j)) :
    HasLiftingProperty i (colimMap p) := by
  refine ⟨fun {t b} sq => ?_⟩
  have hA := isColimitOfPreserves (coyoneda.obj (op X)) (colimit.isColimit A)
  have hBX := isColimitOfPreserves (coyoneda.obj (op X)) (colimit.isColimit B)
  have hB := isColimitOfPreserves (coyoneda.obj (op Y)) (colimit.isColimit B)
  obtain ⟨k, t', ht'⟩ := Types.jointly_surjective_of_isColimit hA t
  obtain ⟨k', b', hb'⟩ := Types.jointly_surjective_of_isColimit hB b
  change t' ≫ colimit.ι A k = t at ht'
  change b' ≫ colimit.ι B k' = b at hb'
  let m := IsFiltered.max k k'
  let t₁ := t' ≫ A.map (IsFiltered.leftToMax k k')
  let b₁ := b' ≫ B.map (IsFiltered.rightToMax k k')
  have ht₁ : t₁ ≫ colimit.ι A m = t := by
    rw [Category.assoc, colimit.w, ht']
  have hb₁ : b₁ ≫ colimit.ι B m = b := by
    rw [Category.assoc, colimit.w, hb']
  have heq : (coyoneda.obj (op X)).map (colimit.ι B m) (t₁ ≫ p.app m) =
      (coyoneda.obj (op X)).map (colimit.ι B m) (i ≫ b₁) := by
    change (t₁ ≫ p.app m) ≫ colimit.ι B m = (i ≫ b₁) ≫ colimit.ι B m
    rw [Category.assoc, ← ι_colimMap, ← Category.assoc, ht₁, Category.assoc, hb₁]
    exact sq.w
  obtain ⟨m', f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hBX _ _).1 heq
  change (t₁ ≫ p.app m) ≫ B.map f = (i ≫ b₁) ≫ B.map f at hf
  let t₂ := t₁ ≫ A.map f
  let b₂ := b₁ ≫ B.map f
  have sq₂ : CommSq t₂ i (p.app m') b₂ :=
    ⟨by
      change (t₁ ≫ A.map f) ≫ p.app m' = i ≫ b₁ ≫ B.map f
      rw [Category.assoc, p.naturality, ← Category.assoc, hf, Category.assoc]⟩
  have hfill := (hp m').sq_hasLift sq₂
  let ℓ := sq₂.lift
  refine ⟨⟨{ l := ℓ ≫ colimit.ι A m', fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, sq₂.fac_left]
    change (t₁ ≫ A.map f) ≫ colimit.ι A m' = t
    rw [Category.assoc, colimit.w, ht₁]
  · rw [Category.assoc, ι_colimMap, ← Category.assoc, sq₂.fac_right]
    change (b₁ ≫ B.map f) ≫ colimit.ι B m' = b
    rw [Category.assoc, colimit.w, hb₁]

/-- **Filtered colimits of trivial Kan fibrations are trivial Kan fibrations.** -/
theorem rlp_I_colimMap {A B : J ⥤ SSet.{u}} (p : A ⟶ B)
    (hp : ∀ j, SSet.modelCategoryQuillen.I.rlp (p.app j)) :
    SSet.modelCategoryQuillen.I.rlp (colimMap p) := by
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_colimMap _ p (fun j => hp j _ ⟨n⟩)

end StableAdams.ConnectiveComplexKTheory.KQFiltered
