module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

set_option autoImplicit false
open CategoryTheory
namespace StableAdams.OddSphereHomotopyType.Rational

theorem module_injective (M : ModuleCat.{0} ℚ) : Injective M where
  factors g f _ := by
    obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property f.hom
      ((ModuleCat.mono_iff_injective f).mp inferInstance) g.hom
    exact ⟨ModuleCat.ofHom h, ModuleCat.hom_ext hh⟩

end StableAdams.OddSphereHomotopyType.Rational
