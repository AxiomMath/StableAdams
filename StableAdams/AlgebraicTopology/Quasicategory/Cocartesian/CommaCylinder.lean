module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.ComponentTransport
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.PreservesMono
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.CommaCylinder

noncomputable section
universe u
variable {B : Type u} [SmallCategory B] {E : SSet.{u}} (p : E ⟶ nerve B)

def cylinder {b c : B} (f : b ⟶ c) {K : SSet.{u}} (H : K ⊗ Δ[1] ⟶ E)
    (hB : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm
      (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f)) :
    K ⊗ Δ[1] ⟶ CommaRect.LB p c :=
  pullback.lift H
    (snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ComponentTransport.commaArrow f)))
    (by
      rw [hB, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp]
      erw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
      change ComposableArrows.mk₁ f = (nerveMap (Over.forget c)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (ComponentTransport.commaArrow f))
      rw [nerveMap_app_mk₁]
      rfl)

theorem cylinder_zero {b c : B} (f : b ⟶ c) {K : SSet.{u}}
    (s : K ⟶ (CommaRect.Eb p b : SSet.{u})) (H : K ⊗ Δ[1] ⟶ E)
    (hB : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm
      (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (h0 : CoCart.vI K 0 ≫ H = s ≫ (CommaRect.Eb p b).ι) :
    CoCart.vI K 0 ≫ cylinder p f H hB = s ≫ CommaRect.incl p b ≫ CommaRect.LBmap p f := by
  apply pullback.hom_ext
  · simp only [Category.assoc, cylinder, pullback.lift_fst, CommaRect.LBmap_fst,
      CommaRect.incl_fst, h0]
  · simp only [Category.assoc, cylinder, pullback.lift_snd, CommaRect.LBmap_snd]
    rw [reassoc_of% CommaRect.incl_snd]
    rw [← Category.assoc, CoCart.vI, lift_snd, SSet.const_comp]
    simp only [SSet.const_comp, SSet.comp_const]
    congr 1
    apply ComposableArrows.ext₀
    change Over.mk f = Over.mk ((𝟙 b) ≫ f)
    rw [Category.id_comp]

theorem cylinder_one {b c : B} (f : b ⟶ c) {K : SSet.{u}}
    (t : K ⟶ (CommaRect.Eb p c : SSet.{u})) (H : K ⊗ Δ[1] ⟶ E)
    (hB : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm
      (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (h1 : CoCart.vI K 1 ≫ H = t ≫ (CommaRect.Eb p c).ι) :
    CoCart.vI K 1 ≫ cylinder p f H hB = t ≫ CommaRect.incl p c := by
  apply pullback.hom_ext
  · simp only [Category.assoc, cylinder, pullback.lift_fst, CommaRect.incl_fst, h1]
  · simp only [Category.assoc, cylinder, pullback.lift_snd, CommaRect.incl_snd]
    rw [← Category.assoc, CoCart.vI, lift_snd, SSet.const_comp, SSet.comp_const]
    congr 1

theorem vI_zero (K : SSet.{u}) : CoCart.vI K 0 = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

theorem vI_one (K : SSet.{u}) : CoCart.vI K 1 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

end
end StableAdams.PicardGammaSpace.CommaCylinder
