module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.PresentationMap
public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Presentation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.InvertibleGroupLike

noncomputable section
universe u

section Maps

variable {E D : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (q : D ⟶ CoCart.NFin.{u})
  (hp : leftFibrations p) (hq : leftFibrations q)
  (hm : CoCart.IsSymMonPresentation p) (hn : CoCart.IsSymMonPresentation q)
  (g : D ⟶ E) (hg : g ≫ p = q)

def componentHom :
    letI := InvertibleComponents.componentMonoid p hp hm
    letI := InvertibleComponents.componentMonoid q hq hn
    (CommaRect.Eb q (CoCart.pt 1) : SSet.{u}).π₀ →*
      (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀ := by
  let := InvertibleComponents.componentMonoid p hp hm
  let := InvertibleComponents.componentMonoid q hq hn
  refine
    { toFun := mapπ₀ (InvertibleMaps.fibreMap p q g hg 1)
      map_one' := ?_
      map_mul' := ?_ }
  · obtain ⟨x, hx⟩ := InvertibleComponents.unit_exists q hq hn
    rw [← InvertibleComponents.unit_component q hq hn x hx]
    exact InvertibleComponents.unit_component p hp hm _
      (InvertibleMaps.unit_map p q hp g hg x hx)
  · intro a b
    obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    obtain ⟨z, hz⟩ := InvertibleComponents.tensor_exists q hq hn x y
    rw [InvertibleComponents.tensor_component q hq hn x y z hz]
    exact (InvertibleComponents.tensor_component p hp hm _ _ _
      (InvertibleMaps.tensor_map p q hp hq g hg x y z hz)).symm

end Maps

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})
  (hp : leftFibrations p) (hm : CoCart.IsSymMonPresentation p)

abbrev q := InvertiblePicard.projection p hp hm
abbrev hq := (InvertiblePicard.picard_properties p hp hm).1
abbrev hmq := (InvertiblePicard.picard_properties p hp hm).2

def inclusion :
    (RelativeCore.relativeCore
      (FullMonoidal.projection p (InvertiblePicard.P p hp hm)) : SSet.{u}) ⟶ E :=
  (RelativeCore.relativeCore
    (FullMonoidal.projection p (InvertiblePicard.P p hp hm))).ι ≫
      (TermFam.full (InvertiblePicard.P p hp hm)).ι

theorem inclusion_over : inclusion p hp hm ≫ p = q p hp hm := by
  simp only [inclusion, q, InvertiblePicard.projection, FullMonoidal.picardProjection,
    FullMonoidal.projection, Category.assoc]

def inclusionHom :
    letI := InvertibleComponents.componentMonoid p hp hm
    letI := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
    (CommaRect.Eb (q p hp hm) (CoCart.pt 1) : SSet.{u}).π₀ →*
      (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀ :=
  componentHom p (q p hp hm) hp (hq p hp hm) hm (hmq p hp hm)
    (inclusion p hp hm) (inclusion_over p hp hm)

def fibreComponentsEquiv :
    (CommaRect.Eb (q p hp hm) (CoCart.pt 1) : SSet.{u}).π₀ ≃
      (InvertiblePicard.unitFibre p hp hm).π₀ :=
  Equiv.ofBijective (mapπ₀ (ComponentSegal.fibreIso (q p hp hm) 1).inv)
    (SSetW.isWeakEquivalence_of_isIso (ComponentSegal.fibreIso (q p hp hm) 1).inv).bijective_mapπ₀

def unitsEquiv :
    letI := InvertibleComponents.componentMonoid p hp hm
    (CommaRect.Eb (q p hp hm) (CoCart.pt 1) : SSet.{u}).π₀ ≃
      (CommaRect.Eb p (CoCart.pt 1) : SSet.{u}).π₀ˣ := by
  let := InvertibleComponents.componentMonoid p hp hm
  exact (fibreComponentsEquiv p hp hm).trans
    ((InvertiblePicard.unitComponentsEquiv p hp hm).trans
      (InvertibleCoreComponents.componentEquiv p hp hm))

theorem unitsEquiv_val (a : (CommaRect.Eb (q p hp hm) (CoCart.pt 1) : SSet.{u}).π₀) :
    letI := InvertibleComponents.componentMonoid p hp hm
    letI := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
    (unitsEquiv p hp hm a).val = inclusionHom p hp hm a := by
  let := InvertibleComponents.componentMonoid p hp hm
  let := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
  change (InvertibleCoreComponents.componentUnit p hp hm _).val = _
  rw [InvertibleCoreComponents.componentUnit_val]
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  rfl

theorem unitsEquiv_mul
    (a b : (CommaRect.Eb (q p hp hm) (CoCart.pt 1) : SSet.{u}).π₀) :
    letI := InvertibleComponents.componentMonoid p hp hm
    letI := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
    unitsEquiv p hp hm (a * b) = unitsEquiv p hp hm a * unitsEquiv p hp hm b := by
  let := InvertibleComponents.componentMonoid p hp hm
  let := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
  apply Units.ext
  rw [Units.val_mul, unitsEquiv_val, unitsEquiv_val, unitsEquiv_val, map_mul]

theorem unitsEquiv_one :
    letI := InvertibleComponents.componentMonoid p hp hm
    letI := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
    unitsEquiv p hp hm 1 = 1 := by
  let := InvertibleComponents.componentMonoid p hp hm
  let := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
  apply Units.ext
  rw [unitsEquiv_val, map_one]
  rfl

theorem all_components_isUnit :
    letI := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
    ∀ a : (CommaRect.Eb (q p hp hm) (CoCart.pt 1) : SSet.{u}).π₀, IsUnit a := by
  let := InvertibleComponents.componentMonoid p hp hm
  let := InvertibleComponents.componentMonoid (q p hp hm) (hq p hp hm) (hmq p hp hm)
  intro a
  apply (SegalTypes.component_inverse_iff (InvertibleComponents.F (q p hp hm) (hq p hp hm))
    (ComponentSegal.segal_bijective (q p hp hm) (hq p hp hm) (hmq p hp hm)) a).mpr
  refine ⟨(unitsEquiv p hp hm).symm ((unitsEquiv p hp hm a)⁻¹), ?_⟩
  change a * (unitsEquiv p hp hm).symm ((unitsEquiv p hp hm a)⁻¹) = 1
  apply (unitsEquiv p hp hm).injective
  rw [unitsEquiv_mul, Equiv.apply_symm_apply, unitsEquiv_one, mul_inv_cancel]

theorem presentation_picard :
    let r := InvertiblePresentation.projection p hm
    leftFibrations r ∧ CoCart.IsSymMonPresentation r ∧
      (letI := InvertibleComponents.componentMonoid r
        (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2
       ∀ a : (CommaRect.Eb r (CoCart.pt 1) : SSet.{u}).π₀, IsUnit a) := by
  exact ⟨(InvertiblePresentation.properties p hm).1,
    (InvertiblePresentation.properties p hm).2,
    all_components_isUnit (InvertiblePresentation.coreProjection p)
      (InvertiblePresentation.core_left p hm) (InvertiblePresentation.core_monoidal p hm)⟩

end
end StableAdams.PicardGammaSpace.InvertibleGroupLike
