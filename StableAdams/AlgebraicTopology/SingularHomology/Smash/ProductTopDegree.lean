module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Product
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Scalar multiplication on the top homology of a product

When the homology above the specified degree of each factor vanishes, only the
tensor of the two top groups contributes in the sum degree.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SmashHomologyInputs

variable {K : Type u} [CommRing K]

/-- The only potentially nonzero Künneth summand in degree `a + b` has scalar
equal to the product of the two top-degree scalars. -/
theorem homologyMap_tensor_top_nsmul {X Y : TopCat.{u}} (f : X ⟶ X) (g : Y ⟶ Y)
    (M N : ModuleCat.{u} K) [Module.Projective K M] [Module.Projective K N]
    [∀ j, Projective (H M X j)] [∀ j, Projective (H N Y j)]
    (a b c d : ℕ) (hX : ∀ j, a < j → IsZero (H M X j))
    (hY : ∀ j, b < j → IsZero (H N Y j))
    (hf : Hmap M f a = c • 𝟙 _) (hg : Hmap N g b = d • 𝟙 _) :
    Hmap (M ⊗ N) (f ⊗ₘ g) (a + b) = (c * d) • 𝟙 _ := by
  have ht : GradedObject.Monoidal.tensorHom (Hmap M f) (Hmap N g) (a + b) =
      (c * d) • 𝟙 _ := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h => ?_
    rw [GradedObject.Monoidal.ι_tensorHom, Preadditive.comp_nsmul, Category.comp_id]
    by_cases hp : a < p
    · have hz : 𝟙 (H M X p ⊗ H N Y q) = 0 := by
        rw [← id_tensorHom_id, (hX p hp).eq_of_src (𝟙 _) 0]
        simp
      have hi := (Category.id_comp
        (GradedObject.Monoidal.ιTensorObj (H M X) (H N Y) p q (a + b) h)).symm
      rw [hz, zero_comp] at hi
      rw [hi, comp_zero, nsmul_zero]
    by_cases hq : b < q
    · have hz : 𝟙 (H M X p ⊗ H N Y q) = 0 := by
        rw [← id_tensorHom_id, (hY q hq).eq_of_src (𝟙 _) 0]
        simp
      have hi := (Category.id_comp
        (GradedObject.Monoidal.ιTensorObj (H M X) (H N Y) p q (a + b) h)).symm
      rw [hz, zero_comp] at hi
      rw [hi, comp_zero, nsmul_zero]
    have ep : p = a := by omega
    have eq : q = b := by omega
    subst p
    subst q
    rw [hf, hg, ← natCast_zsmul, ← natCast_zsmul, zsmul_tensorHom, tensorHom_zsmul,
      natCast_zsmul, natCast_zsmul, smul_smul, id_tensorHom_id, Preadditive.nsmul_comp,
      Category.id_comp]
  have := TopCat.isIso_singularHomologyKunneth_of_projective_homology X Y M N (a + b)
  apply (cancel_epi (TopCat.singularHomologyKunneth X Y M N (a + b))).mp
  rw [← TopCat.singularHomologyKunneth_naturality f g M N (a + b)]
  change GradedObject.Monoidal.tensorHom (Hmap M f) (Hmap N g) (a + b) ≫
      TopCat.singularHomologyKunneth X Y M N (a + b) = _
  rw [ht, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

/-- With unit coefficients, the product map has scalar `c * d` on the sum
of the top degrees. -/
theorem homologyMap_prod_top_nsmul {X Y : TopCat.{u}} (f : X ⟶ X) (g : Y ⟶ Y)
    [∀ j, Projective (H (𝟙_ (ModuleCat.{u} K)) X j)]
    [∀ j, Projective (H (𝟙_ (ModuleCat.{u} K)) Y j)]
    (a b c d : ℕ)
    (hX : ∀ j, a < j → IsZero (H (𝟙_ (ModuleCat.{u} K)) X j))
    (hY : ∀ j, b < j → IsZero (H (𝟙_ (ModuleCat.{u} K)) Y j))
    (hf : Hmap (𝟙_ (ModuleCat.{u} K)) f a = c • 𝟙 _)
    (hg : Hmap (𝟙_ (ModuleCat.{u} K)) g b = d • 𝟙 _) :
    Hmap (𝟙_ (ModuleCat.{u} K)) (f ⊗ₘ g) (a + b) = (c * d) • 𝟙 _ := by
  let e := (singularHomologyFunctor (ModuleCat.{u} K) (a + b)).mapIso
    (λ_ (𝟙_ (ModuleCat.{u} K)))
  apply (cancel_epi (e.hom.app (X ⊗ Y))).mp
  rw [← e.hom.naturality (f ⊗ₘ g)]
  change Hmap ((𝟙_ (ModuleCat.{u} K)) ⊗ (𝟙_ (ModuleCat.{u} K))) (f ⊗ₘ g) (a + b) ≫
      e.hom.app (X ⊗ Y) = _
  rw [homologyMap_tensor_top_nsmul f g _ _ a b c d hX hY hf hg,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

end StableAdams.ArithmeticFractureSquare.SmashHomologyInputs
