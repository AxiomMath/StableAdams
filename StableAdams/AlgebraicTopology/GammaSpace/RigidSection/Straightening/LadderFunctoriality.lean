module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Ladder
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The straightening step on identity ladders

The step maps of an identity ladder are identities: `arrowMap_id`, `midMap_id`, `hatMap_id`.
-/

open CategoryTheory Limits
open StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

variable {C : Type w} [Category.{v} C]

section Step

theorem arrowMap_id {X Y₀ : C ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (sq : f₀ ≫ 𝟙 Y₀ = 𝟙 X ≫ f₀) :
    arrowMap (𝟙 X) (𝟙 Y₀) sq = 𝟙 (arrowF f₀) :=
  NatTrans.ext (funext fun _ => Arrow.hom_ext _ _ rfl rfl)

theorem midMap_id {X Y₀ : C ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (sq : f₀ ≫ 𝟙 Y₀ = 𝟙 X ≫ f₀) :
    midMap (𝟙 X) (𝟙 Y₀) sq = 𝟙 (mid f₀) := by
  rw [midMap, arrowMap_id]
  exact Functor.whiskerRight_id' _

theorem hatMap_id {X Y₀ X₁ : C ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (g₀ : X₁ ⟶ Y₀) (sq : f₀ ≫ 𝟙 Y₀ = 𝟙 X ≫ f₀)
    (sg : 𝟙 X₁ ≫ g₀ = g₀ ≫ 𝟙 Y₀) : hatMap (𝟙 X) (𝟙 Y₀) sq (𝟙 X₁) sg = 𝟙 (hat f₀ g₀) := by
  apply pullback.hom_ext
  · rw [hatMap_prM, midMap_id, Category.comp_id, Category.id_comp]
  · rw [hatMap_jM, Category.comp_id, Category.id_comp]

end Step

end StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
