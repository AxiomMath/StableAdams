module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.CoreComponents
public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.FullRestriction
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.InvertiblePicard

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})
  (hp : leftFibrations p) (hm : CoCart.IsSymMonPresentation p)

abbrev P := InvertibleRestriction.predicate p hp hm
abbrev projection := FullMonoidal.picardProjection p (P p hp hm)
abbrev unitFibre := (CoCart.fib (projection p hp hm) (CoCart.vtx 1) : SSet.{u})

theorem unit_predicate (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    P p hp hm x.val ↔ InvertibleComponents.IsInvertible p hp hm
      ((ComponentSegal.fibreIso p 1).hom.app _ x) :=
  (InvertibleRestriction.predicate_coCartFibre_iff p hp hm x).trans
    (InvertibleRestriction.fibrePredicate_one p hp hm _)

def fullUnitIso :
    (TermFam.full (FullMonoidal.fiberPredicate p (P p hp hm) (CoCart.vtx 1)) : SSet.{u}) ≅
      (InvertibleCoreComponents.full p hp hm : SSet.{u}) where
  hom := FullRestriction.fullMap (ComponentSegal.fibreIso p 1).hom _ _
    fun x hx => (unit_predicate p hp hm x).mp hx
  inv := FullRestriction.fullMap (ComponentSegal.fibreIso p 1).inv _ _
    fun x hx => (unit_predicate p hp hm ((ComponentSegal.fibreIso p 1).inv.app _ x)).mpr hx
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

def unitIso : unitFibre p hp hm ≅ InvertibleCoreComponents.core p hp hm := by
  let := hm.1.1
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  let := LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1))
  exact FullMonoidal.picardFiberIso p (P p hp hm) 1 ≪≫
    { hom := Core.coreMap (fullUnitIso p hp hm).hom
      inv := Core.coreMap (fullUnitIso p hp hm).inv
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl }

def unitComponentsEquiv :
    (unitFibre p hp hm).π₀ ≃ (InvertibleCoreComponents.core p hp hm).π₀ :=
  Equiv.ofBijective (mapπ₀ (unitIso p hp hm).hom)
    (SSetW.isWeakEquivalence_of_isIso (unitIso p hp hm).hom).bijective_mapπ₀

theorem picard_properties :
    leftFibrations (projection p hp hm) ∧
      CoCart.IsSymMonPresentation (projection p hp hm) :=
  (InvertibleRestriction.invertible_full_restriction p hp hm).2

end
end StableAdams.PicardGammaSpace.InvertiblePicard
