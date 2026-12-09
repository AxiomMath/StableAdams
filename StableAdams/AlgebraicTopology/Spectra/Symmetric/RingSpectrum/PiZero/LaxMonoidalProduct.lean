module

public import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₁ u₂
namespace StableAdams.EilenbergMacLanePiZero
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
 [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
theorem lax_unit_product {X Y : C} (g : 𝟙_ C ⟶ X) (f : 𝟙_ C ⟶ Y) :
 Functor.LaxMonoidal.ε F ≫ F.map ((ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ f)) =
 (ρ_ (𝟙_ D)).inv ≫
 ((Functor.LaxMonoidal.ε F ≫ F.map g) ⊗ₘ
  (Functor.LaxMonoidal.ε F ≫ F.map f)) ≫
 Functor.LaxMonoidal.μ F X Y := by
 have h :
     (ρ_ (𝟙_ D)).inv ≫
       (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F) ≫
       Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C) =
     Functor.LaxMonoidal.ε F ≫ F.map (ρ_ (𝟙_ C)).inv := by
   rw [Functor.LaxMonoidal.tensorHom_ε_comp_μ,
     rightUnitor_naturality_assoc]
   simp
 rw [Functor.map_comp, ← tensorHom_comp_tensorHom]
 simp only [Category.assoc]
 rw [Functor.LaxMonoidal.μ_natural]
 exact (Category.assoc _ _ _).symm.trans
   ((congrArg (· ≫ F.map (g ⊗ₘ f)) h.symm).trans (by simp only [Category.assoc]))
end StableAdams.EilenbergMacLanePiZero
