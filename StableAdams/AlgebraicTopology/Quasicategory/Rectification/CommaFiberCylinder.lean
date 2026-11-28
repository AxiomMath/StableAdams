module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.ComponentTransport
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.PreservesMono
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace SSet

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {B : Type u} [SmallCategory B] {E K : SSet.{u}}

private abbrev overEdge {a b : B} (f : a ⟶ b) : (Δ[1] : SSet.{u}) ⟶ nerve (Over b) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (ComponentTransport.commaArrow f))

private theorem overEdge_forget {a b : B} (f : a ⟶ b) :
    overEdge f ≫ nerveMap (Over.forget b) =
      SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f) := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp]
  erw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
  change (nerveMap (Over.forget b)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (ComponentTransport.commaArrow f)) = _
  exact nerveMap_app_mk₁ (Over.forget b) (ComponentTransport.commaArrow f)

def commaCylinder (p : E ⟶ nerve B) {a b : B} (f : a ⟶ b)
    (H : K ⊗ Δ[1] ⟶ E)
    (hH : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm
      (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f)) :
    K ⊗ Δ[1] ⟶ CommaRect.LB p b :=
  pullback.lift H (snd _ _ ≫ overEdge f)
    (by rw [Category.assoc, overEdge_forget, hH])

theorem commaCylinder_zero (p : E ⟶ nerve B) {a b : B} (f : a ⟶ b)
    (H : K ⊗ Δ[1] ⟶ E)
    (hH : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm
      (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (s : K ⟶ (CommaRect.Eb p a : SSet.{u}))
    (hs : CoCart.vI K 0 ≫ H = s ≫ (CommaRect.Eb p a).ι) :
    CoCart.vI K 0 ≫ commaCylinder p f H hH =
      s ≫ CommaRect.incl p a ≫ CommaRect.LBmap p f := by
  apply pullback.hom_ext
  · simp only [commaCylinder, Category.assoc, pullback.lift_fst, CommaRect.LBmap_fst,
      CommaRect.incl_fst, hs]
  · simp only [commaCylinder, Category.assoc, pullback.lift_snd, CommaRect.LBmap_snd]
    rw [reassoc_of% CommaRect.incl_snd]
    simp only [CoCart.vI, lift_snd_assoc, SSet.const_comp, SSet.comp_const]
    apply congrArg (fun v : (nerve (Over b)) _⦋0⦌ ↦ SSet.const (X := K) v)
    apply ComposableArrows.ext₀
    change Over.mk f = Over.mk ((𝟙 a) ≫ f)
    rw [Category.id_comp]

theorem commaCylinder_one (p : E ⟶ nerve B) {a b : B} (f : a ⟶ b)
    (H : K ⊗ Δ[1] ⟶ E)
    (hH : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm
      (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f))
    (t : K ⟶ (CommaRect.Eb p b : SSet.{u}))
    (ht : CoCart.vI K 1 ≫ H = t ≫ (CommaRect.Eb p b).ι) :
    CoCart.vI K 1 ≫ commaCylinder p f H hH = t ≫ CommaRect.incl p b := by
  apply pullback.hom_ext
  · simp only [commaCylinder, Category.assoc, pullback.lift_fst, CommaRect.incl_fst, ht]
  · simp only [commaCylinder, Category.assoc, pullback.lift_snd, CommaRect.incl_snd,
      CoCart.vI, lift_snd_assoc, SSet.const_comp, SSet.comp_const]
    apply congrArg SSet.const
    apply ComposableArrows.ext₀
    rfl

end StableAdams.EvenPicardSpectrum.MayRectification
