module

public import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.LaxMonoidalProduct

@[expose] public section
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₁ u₂
namespace StableAdams.EilenbergMacLanePiZero
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
 [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
theorem lax_unit_product_post {X Y Z : C}
 (g : 𝟙_ C ⟶ X) (f : 𝟙_ C ⟶ Y) (m : X ⊗ Y ⟶ Z) :
 Functor.LaxMonoidal.ε F ≫ F.map ((ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ f) ≫ m) =
 (ρ_ (𝟙_ D)).inv ≫
 ((Functor.LaxMonoidal.ε F ≫ F.map g) ⊗ₘ
  (Functor.LaxMonoidal.ε F ≫ F.map f)) ≫
 Functor.LaxMonoidal.μ F X Y ≫ F.map m := by
 simpa only [Functor.map_comp, Category.assoc] using
  congrArg (· ≫ F.map m) (lax_unit_product F g f)

end StableAdams.EilenbergMacLanePiZero
