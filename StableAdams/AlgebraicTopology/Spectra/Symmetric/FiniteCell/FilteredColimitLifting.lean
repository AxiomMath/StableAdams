module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace FilteredRLP
noncomputable section
attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {J : Type} [SmallCategory J] [IsFiltered J]

local instance : IsCardinalFiltered J Cardinal.aleph0.{0} :=
  (isCardinalFiltered_aleph0_iff J).2 inferInstance

theorem rlp_colimMap {A B : J ⥤ SymmetricSpectrum} (p : A ⟶ B)
    (hp : ∀ j, genI.rlp (p.app j)) : genI.rlp (colimMap p) := by
  intro X Y i hi
  have : IsFinitelyPresentable.{0} X := (genI_isFinitelyPresentable hi).1
  have : IsFinitelyPresentable.{0} Y := (genI_isFinitelyPresentable hi).2
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨k, t', ht'⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    Cardinal.aleph0 (colimit.isColimit A) t
  obtain ⟨k', b', hb'⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    Cardinal.aleph0 (colimit.isColimit B) b
  change t' ≫ colimit.ι A k = t at ht'
  change b' ≫ colimit.ι B k' = b at hb'
  let m := IsFiltered.max k k'
  let t₁ := t' ≫ A.map (IsFiltered.leftToMax k k')
  let b₁ := b' ≫ B.map (IsFiltered.rightToMax k k')
  have ht₁ : t₁ ≫ colimit.ι A m = t := by rw [Category.assoc, colimit.w, ht']
  have hb₁ : b₁ ≫ colimit.ι B m = b := by rw [Category.assoc, colimit.w, hb']
  have he : (t₁ ≫ p.app m) ≫ colimit.ι B m = (i ≫ b₁) ≫ colimit.ι B m := by
    rw [Category.assoc, ← ι_colimMap, ← Category.assoc, ht₁, Category.assoc, hb₁]
    exact sq.w
  obtain ⟨m', f, hf⟩ := IsCardinalPresentable.exists_eq_of_isColimit'
    Cardinal.aleph0 (colimit.isColimit B) (t₁ ≫ p.app m) (i ≫ b₁) he
  let t₂ := t₁ ≫ A.map f
  let b₂ := b₁ ≫ B.map f
  have sq₂ : CommSq t₂ i (p.app m') b₂ := ⟨by
    change (t₁ ≫ A.map f) ≫ p.app m' = i ≫ b₁ ≫ B.map f
    rw [Category.assoc, p.naturality, ← Category.assoc, hf, Category.assoc]⟩
  have := (hp m' _ hi).sq_hasLift sq₂
  refine ⟨⟨{ l := sq₂.lift ≫ colimit.ι A m', fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, sq₂.fac_left]
    change (t₁ ≫ A.map f) ≫ colimit.ι A m' = t
    rw [Category.assoc, colimit.w, ht₁]
  · rw [Category.assoc, ι_colimMap, ← Category.assoc, sq₂.fac_right]
    change (b₁ ≫ B.map f) ≫ colimit.ι B m' = b
    rw [Category.assoc, colimit.w, hb₁]

end
end FilteredRLP
end StableAdams.FiniteCellSpectra
